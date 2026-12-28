import Langlands.Stabilization.Geometric.UnipotentUnitColumns
import Langlands.Stabilization.Geometric.UnipotentIdentityProjection

/-! # Nonzero transfer images and normalization at the added places -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}

namespace GlobalCentralTorus.UnramifiedProduct.Indexed

variable [DecidableEq (Place F)] {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {P : GlobalCentralTorus.UnramifiedProduct D E} (I : P.Indexed)

/-- Scale an added test at one extended index. Its value becomes one when
its original value there was nonzero. -/
def normalizeAt (k : I.Stable) (u : P.tests) : P.tests := (I.stableOrbital k u)⁻¹ • u

theorem normalizeAt_apply (k : I.Stable) (u : P.tests) (h : I.stableOrbital k u ≠ 0) :
    I.stableOrbital k (I.normalizeAt k u) = 1 := by simp [normalizeAt,h]

end GlobalCentralTorus.UnramifiedProduct.Indexed

namespace RealizedTransfer

variable {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {A : RealizedTransfer D c}

theorem Match.smul (H : A.data.Hypotheses) {f : T.space} {g : A.tests.space}
    (h : A.Match f g) (z : ℂ) : A.Match (z • f) (z • g) := by
  obtain ⟨a,b,rfl,hab,hg⟩ := h
  refine ⟨z • a,z • b,map_smul _ _ _,(A.data.graphAt H A.good _ _).mpr ?_,?_⟩
  · rw [map_smul,map_smul,map_smul,(A.data.graphAt H A.good _ _).mp hab]
  · rw [map_smul]
    exact (smul_sub z g (A.tgt b)) ▸ A.basis.stablyNull.smul_mem z hg

namespace Level.Realizes

variable [DecidableEq (Place F)] {B : A.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E} {Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis}
    {u : P.tests} {v : Q.tests} (r : B.Realizes P Q u v) (H : A.data.Hypotheses)
    (hn : ∀ g ∈ A.basis.stablyNull, Q.tensor g v ∈ B.basis.stablyNull)
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))
    (ha : (A.auxiliary hR hQ hP).HasTransfer ∧ (A.auxiliary hR hQ hP).MatchesBasis)
    (hb : ((B.entry P.subset).auxiliary hR hQ hP).MatchesBasis)
    (J : Q.Indexed) (d : ↥A.basis.Δ) (l : J.Stable) (hd : J.productE d.val l ∈ B.basis.Δ)
    (hw : ζ.WeylConstant V) (hv : D.LocalVariation elliptic) (I : P.Indexed)

include r H hn ha hb hw hv in
/-- A nonzero ambient unit determines the original image and both unit
values, without requiring the original image to be known in advance. -/
theorem restrict_nonzero (y : D.ΔE) (k : I.Stable) (hy : ζ.IsUnipotentPart V y.1)
    (h : B.image ⟨J.productE d.val l,hd⟩ = some (I.productE y k))
    (hk : I.stableOrbital k u ≠ 0) : A.image d = some y ∧ J.stableOrbital l v = I.stableOrbital k u := by
  have he := r.unit_entry H hn hR hQ hP ha hb J d l hd hw hv I y k h y.1 hy y.2
  rw [ite_eq_left (show some y = some ⟨y.1,y.2⟩ from rfl)] at he
  split at he
  · exact ⟨by assumption,he⟩
  · exact False.elim (hk he.symm)

include r H hn ha hb hw hv in
/-- A nonzero auxiliary unit forces the enlarged image to have the
prescribed original coordinate whenever it admits a product expansion. -/
theorem extend_nonzero (y : D.ΔE) (hy : ζ.IsUnipotentPart V y.1) (h : A.image d = some y)
    (hl : J.stableOrbital l v ≠ 0)
    (hf : ∀ x, B.image ⟨J.productE d.val l,hd⟩ = some x → ∃ b k, I.productE b k = x) :
    ∃ k, B.image ⟨J.productE d.val l,hd⟩ = some (I.productE y k) ∧
      J.stableOrbital l v = I.stableOrbital k u := by
  cases hx : B.image ⟨J.productE d.val l,hd⟩ with
  | none =>
    have hm := (r.of_absent H hn hR hQ hP ha hb J d l hd hx).resolve_left hl
    rw [h] at hm
    contradiction
  | some x =>
    obtain ⟨b,k,rfl⟩ := hf x hx
    have he := r.unit_entry H hn hR hQ hP ha hb J d l hd hw hv I b k hx y.1 hy y.2
    rw [ite_eq_left h] at he
    split at he
    · rename_i heq
      obtain rfl : b = y := Option.some.inj heq
      exact ⟨k,rfl,he⟩
    · exact False.elim (hl he)

include r H hn ha hb hw hv in
/-- The nonzero fibres with a specified unit value agree after projection.
The decomposition used here is supplied by `Coverage.decompose`. -/
theorem unit_image_iff (ta : (A.auxiliary hR hQ hP).ToralImages)
    (tb : ((B.entry P.subset).auxiliary hR hQ hP).ToralImages)
    (hd₀ : A.setup.targetCharacter.IsUnipotentPart V d.val.1)
    (hd₁ : A.setup.targetCharacter.IsUnipotentPart W (J.productE d.val l).1)
    (hf : ∀ x : E.ΔE, ζ.IsUnipotentPart W x.1 →
      ∃ b k, I.productE b k = x ∧ ζ.IsUnipotentPart V b.1)
    (y : D.ΔE) (z : ℂ) (hz : z ≠ 0) :
    A.image d = some y ∧ J.stableOrbital l v = z ↔
    ∃ k, B.image ⟨J.productE d.val l,hd⟩ = some (I.productE y k) ∧ I.stableOrbital k u = z := by
  have hf' (x) (hx : B.image ⟨J.productE d.val l,hd⟩ = some x) :=
    hf x ((tb.preservesIdentity ⟨_,hd⟩ x hx).mp hd₁)
  constructor
  · rintro ⟨hy,hl⟩
    obtain ⟨k,hk,he⟩ := r.extend_nonzero H hn hR hQ hP ha hb J d l hd hw hv I y
      ((ta.preservesIdentity d y hy).mp hd₀) hy (hl.trans_ne hz) (fun x hx => by
        obtain ⟨b,k,hbk,_⟩ := hf' x hx
        exact ⟨b,k,hbk⟩)
    exact ⟨k,hk,he.symm.trans hl⟩
  · rintro ⟨k,hk,he⟩
    obtain ⟨b,t,hbt,hb'⟩ := hf' _ hk
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (I.productE_injective (a₁ := (b,t)) (a₂ := (y,k)) hbt)
    obtain ⟨hy,hl⟩ := r.restrict_nonzero H hn hR hQ hP ha hb J d l hd hw hv I _ _ hb' hk (he.trans_ne hz)
    exact ⟨hy,hl.trans he⟩

include r H hn ha hb hw hv in
/-- For a contributing enlarged product, matching of the tensor tests
survives independent normalization at their respective added indices. -/
theorem match_normalized (y : D.ΔE) (k : I.Stable) (hy : ζ.IsUnipotentPart V y.1)
    (h : B.image ⟨J.productE d.val l,hd⟩ = some (I.productE y k))
    (hk : I.stableOrbital k u ≠ 0) {f : T.space} {g : A.tests.space} (hg : A.Match f g) :
    A.image d = some y ∧ I.stableOrbital k (I.normalizeAt k u) = 1 ∧
    J.stableOrbital l (J.normalizeAt l v) = 1 ∧
    (B.entry P.subset).Match (P.tensor f (I.normalizeAt k u)) (Q.tensor g (J.normalizeAt l v)) := by
  obtain ⟨ha',he⟩ := r.restrict_nonzero H hn hR hQ hP ha hb J d l hd hw hv I y k hy h hk
  refine ⟨ha',I.normalizeAt_apply k u hk,J.normalizeAt_apply l v (he.trans_ne hk),?_⟩
  unfold GlobalCentralTorus.UnramifiedProduct.Indexed.normalizeAt
  rw [map_smul,map_smul,he]
  exact Match.smul (A := B.entry P.subset) H (r.match_tensor H hn hg) _

end Level.Realizes
end RealizedTransfer
end Langlands.Stabilization.Geometric

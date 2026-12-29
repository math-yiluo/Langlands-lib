import Langlands.Stabilization.Geometric.UnipotentHeckeDetection

/-! # Projection of transfer images by matching finite Hecke tests -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.Stabilization.Ordinary.RealizedTests
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricRange Langlands.Stabilization.Geometric.Descent.BasisTransport PlaceProjection
variable {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}

namespace DistributionBasis

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

theorem exists_endoscopic_ne (y : D.ΔE) : ∃ f, D.endoscopic y f ≠ 0 := by
  by_contra! hz
  exact (D.B y.1).ne_zero y.2 (Subtype.ext (LinearMap.ext hz))

/-- A normalized evaluation identity supported on one block determines
both the index and the multiplier. -/
theorem compare_normalized (x : Option D.ΔE) (y : D.ΔE) (z : ℂ)
    (hp : ∀ b, x = some b → b.1 = y.1)
    (he : ∀ f, z * D.blockSum (imageBlocks D x) f = D.blockSum (imageBlocks D (some y)) f) :
    x = some y ∧ z = 1 := by
  cases x with
  | none =>
    obtain ⟨f,hf⟩ := exists_endoscopic_ne y
    have h := he f
    simp only [image_eval,mul_zero] at h
    exact (hf h.symm).elim
  | some b =>
    obtain ⟨p,i⟩ := b
    obtain ⟨q,j⟩ := y
    obtain rfl : p = q := hp _ rfl
    simp only [image_eval] at he
    have hb : z • D.B p i = D.B p j := Subtype.ext (LinearMap.ext he)
    have h := congrArg (fun t => (D.B p).repr t j) hb
    by_cases hij : i = j
    · subst i
      exact ⟨rfl,by simpa using h⟩
    · simp [Ne.symm hij] at h

end DistributionBasis

namespace RealizedTransfer.Level

variable [DecidableEq (Place F)] {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
    {T : GeometricTests ζ V} {U : GeometricTests ζ W} {D : DistributionBasis ζ V T}
    {E : DistributionBasis ζ W U} {c : ProperClass S V} {A : RealizedTransfer D c} {B : A.Level E}
    {P : GlobalCentralTorus.UnramifiedProduct D E} {Q : GlobalCentralTorus.UnramifiedProduct A.basis B.basis}
    (H : A.data.Hypotheses) (hs : finiteHecke ζ (W \ V) ≤ P.tests)
    (ht : finiteHecke A.setup.targetCharacter (W \ V) ≤ Q.tests)
    (I : P.Indexed) (k : I.Stable)
    (hk : ∃ g : finiteHecke ζ (W \ V), I.stableOrbital k (Submodule.inclusion hs g) ≠ 0)

/-- Choose matching added factors normalized in a specified ambient coordinate. -/
def normalizedPair : ↥(insertedPairs P Q) :=
  ⟨(normalized_pair P Q H hs ht I k hk).choose,(normalized_pair P Q H hs ht I k hk).choose_spec.1⟩

theorem normalizedPair_apply : I.stableOrbital k (normalizedPair H hs ht I k hk).val.1 = 1 :=
  (normalized_pair P Q H hs ht I k hk).choose_spec.2

namespace Realizes

variable {u : P.tests} {v : Q.tests} (r : B.Realizes P Q u v)
    (hR : Realization.DerivedDimensionStatement (F := F))
    (hQ : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F))
    (hP : Realization.PrincipalStatement (F := F))
    (ha : (A.auxiliary hR hQ hP).HasTransfer ∧ (A.auxiliary hR hQ hP).MatchesBasis)
    (hb : ((B.entry P.subset).auxiliary hR hQ hP).MatchesBasis)
    (J : Q.Indexed) (d : ↥A.basis.Δ) (l : J.Stable) (hd : J.productE d.val l ∈ B.basis.Δ)
    (hu : A.setup.targetCharacter.IsUnipotentPart W (J.productE d.val l).1)
    (y : D.ΔE) (hy : ζ.IsUnipotentPart W (I.productE y k).1)
    (h : B.image ⟨J.productE d.val l,hd⟩ = some (I.productE y k))

include r H in
theorem units_mem : (u,v) ∈ insertedPairs P Q := by
  apply Submodule.subset_span
  refine ⟨A.setup.source.unit,A.setup.target.unit,fun i _ hn =>
    (A.data.inputs H).unit i (fun hi => hn (blocks_mono A.good hi)),?_,?_⟩
  · rw [r.sourceUnit]
    funext x
    apply Finset.prod_congr rfl
    rintro ⟨w|p,hp⟩ _ <;> rfl
  · rw [r.targetUnit]
    funext x
    apply Finset.prod_congr rfl
    rintro ⟨w|p,hp⟩ _
    · rfl
    · have hgood := (A.data.targetGood p (fun e => (Finset.mem_sdiff.mp hp).2 (A.good e))).1
      simp only [LocalLabels.insertedValue,LocalLabels.unitAt,
        Langlands.Stabilization.Ordinary.RealizedLevels.Target.block_unit A.setup hgood]

include r H ha hb hu hy h in
theorem matching_values (e : A.image d = some y) (t : P.tests × Q.tests) (ht' : t ∈ insertedPairs P Q) :
    J.stableOrbital l t.2 = I.stableOrbital k t.1 := by
  obtain ⟨f,hf⟩ := DistributionBasis.exists_endoscopic_ne y
  have he := r.inserted_eval H hR hQ hP ha hb J d l hd hu I y k hy h t ht' f
  rw [e,image_eval] at he
  exact mul_right_cancel₀ hf he

include r H ht hk ha hb hu hy h in
/-- The old transfer image and all added evaluations are determined even
when the two unit values vanish. -/
theorem project_image (ta : (A.auxiliary hR hQ hP).ToralImages)
    (hd₀ : A.setup.targetCharacter.IsUnipotentPart V d.val.1) (hy₀ : ζ.IsUnipotentPart V y.1) :
    A.image d = some y ∧ ∀ t ∈ insertedPairs P Q, J.stableOrbital l t.2 = I.stableOrbital k t.1 := by
  let t := normalizedPair H hs ht I k hk
  have hp (b) (e : A.image d = some b) : b.1 = y.1 :=
    ((ta.preservesIdentity d b e).mp hd₀).unique hy₀
  have he (f : T.space) := r.inserted_eval H hR hQ hP ha hb J d l hd hu I y k hy h t.val t.property f
  have ht' : I.stableOrbital k t.val.1 = 1 := normalizedPair_apply H hs ht I k hk
  simp only [ht',one_mul] at he
  have e := (DistributionBasis.compare_normalized _ y _ hp he).1
  exact ⟨e,r.matching_values H I k hR hQ hP ha hb J d l hd hu y hy h e⟩

end Realizes
end RealizedTransfer.Level
end Langlands.Stabilization.Geometric

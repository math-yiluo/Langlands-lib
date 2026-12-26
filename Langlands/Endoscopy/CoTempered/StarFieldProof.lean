import Langlands.Endoscopy.CoTempered.StarField
import Langlands.Endoscopy.Classification.LocalFactorsProof
import Langlands.Endoscopy.Parameter.ArthurColumns
import Langlands.Endoscopy.Parameter.ParityUniqueness
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity
import Langlands.VirtualRepresentation.Weil.GroupTransport

/-! # From a tensor catalog to the Weil coordinates at a co-tempered key -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MainDiagram
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.FiniteRepresentation GlobalGL Matrix
universe u g r i o t v k

namespace StarFieldModels
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V} (M : StarFieldModels P B)

theorem compatible : GroundCompatible M.models := by
  intro x y w w'
  rw [← Subtype.val_inj, M.agrees, M.agrees, P.base.injective.eq_iff]

theorem at_key (x : Key K) (b : B.C.Block) (w : x.G.Weil) (d a : SL₂) :
    trace ((B.block x.G x.field_eq b).val ((w,d),a)).val =
      trace ((M.rep b).val ((M.models.weil x.G x.field_eq w,d),a)).val := by
  simpa only [MulEquiv.symm_apply_apply] using
    M.models.trace x.G x.field_eq b (M.models.weil x.G x.field_eq w) d a

section
variable {Y : Type u} [Group Y] [TopologicalSpace Y]
    {ρ : ∀ b, ARep nonarchimedean Y (B.C.dim b)}

private theorem on_deligne (R : B.BlockModels ρ) (x : Key K) (b : B.C.Block) (d : SL₂) :
    (ρ b).val ((1,d),1) = 1 ↔ (B.block x.G x.field_eq b).val ((1,d),1) = 1 := by
  obtain ⟨A, hA⟩ := R.compare x.G x.field_eq b
  have he := hA 1 d 1
  rw [map_one] at he
  constructor
  · intro h
    rw [h, Units.val_one, Matrix.toLin'_one] at he
    apply Units.ext
    apply Matrix.toLin'.injective
    apply A.conj.injective
    rw [← he, Units.val_one, Matrix.toLin'_one, LinearEquiv.conj_id]
  · intro h
    apply Units.ext
    apply Matrix.toLin'.injective
    rw [he, h, Units.val_one, Matrix.toLin'_one, LinearEquiv.conj_id]

theorem residual_co (R : B.BlockModels ρ) {x : Key K} (p : B.Presentation x)
    (hx : B.Presents x) (hr : B.Presents p.residual) (hc : x.G.CoTempered x.ψ) :
    p.residual.G.CoTempered p.residual.ψ := by
  apply (B.coTempered_iff_blocks _ hr).mpr
  intro b hb d
  rw [← on_deligne R, on_deligne R x]
  apply (B.coTempered_iff_blocks _ hx).mp hc b _ d
  rw [p.blocks]
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
end

theorem first_trivial (x : Key K) (hx : B.Presents x) (hc : x.G.CoTempered x.ψ)
    (b : B.C.Block) (hb : b ∈ (B.P x).blocks) (d : SL₂) : (M.first b).val (1,d) = 1 := by
  have hi := (on_deligne M.models x b d).mpr ((B.coTempered_iff_blocks x hx).mp hc b hb d)
  apply Units.ext
  apply Matrix.toLinAlgEquiv'.injective
  apply LinearMap.ext
  intro z
  change ((M.first b).val (1,d)).val *ᵥ z = (1 : ComplexGL (B.C.lDim b)).val *ᵥ z
  rw [Units.val_one, one_mulVec]
  let l : ℕ+ := ⟨_, B.C.lPos b⟩
  let n : ℕ+ := ⟨_, B.C.arthurPos b⟩
  apply column_injective (m := l) (0 : Fin n)
  have hact (v : Fin (B.C.dim b) → ℂ) : ((M.rep b).val ((1,d),1)).val *ᵥ v = v := by
    rw [hi, Units.val_one, one_mulVec]
  exact ((M.tensor b).act_first (1,d) (0 : Fin n) z).symm.trans (hact _)

theorem simple_weil (x : Key K) (hx : B.Presents x) (hc : x.G.CoTempered x.ψ)
    (b : B.C.Block) (hb : b ∈ (B.P x).blocks) :
    (matrixObject (wdWeil (artinNorm P.F P.E) (M.first b))).IsIrreducible := by
  let f := MonoidHom.fst (weilSubgroup P.F P.E) SL₂
  have hf : Function.Surjective f := fun w => ⟨(w,1),rfl⟩
  have h (w : weilSubgroup P.F P.E) (d : SL₂) :
      (M.first b).val (w,d) = (M.first b).val (w,1) := by
    calc
      _ = (M.first b).val ((w,1) * (1,d)) := by simp
      _ = _ := by rw [map_mul, M.first_trivial x hx hc b hb, mul_one]
  have he : (wdWeil (artinNorm P.F P.E) (M.first b)).comp f = (M.first b).val := by
    apply MonoidHom.ext
    rintro ⟨w,d⟩
    exact (h w _).trans (h w d).symm
  apply (isIrreducible_restrict_iff f hf _).mp
  change (matrixObject ((wdWeil (artinNorm P.F P.E) (M.first b)).comp f)).IsIrreducible
  rw [he]
  exact M.simple b

def block (x : Key K) (hx : B.Presents x) (hc : x.G.CoTempered x.ψ)
    (b : B.C.Block) (hb : b ∈ (B.P x).blocks) :
    WeilArthurBlock P.F P.E ⟨_, B.C.lPos b⟩ ⟨_, B.C.arthurPos b⟩ :=
  ⟨M.first b, M.rep b, M.tensor b, M.simple_weil x hx hc b hb⟩

private theorem parity_of_trace (ss : CompleteReducibilityStatement.{u}) {m n : ℕ}
    (U : ARep nonarchimedean (weilSubgroup P.F P.E) m)
    (W : ARep nonarchimedean (weilSubgroup P.F P.E) n)
    (h : ∀ w d a, trace (U.val ((w,d),a)).val = trace (W.val ((w,d),a)).val)
    (C : ConjugationData (ASource nonarchimedean (weilSubgroup P.F P.E))) (ε : ℂ) :
    HasParity C U.val ε ↔ HasParity C W.val ε := by
  have he : (matrixObject U.val).representation.character =
      (matrixObject W.val).representation.character := by
    funext z
    change LinearMap.trace ℂ _ (toLin' (U.val z).val) = LinearMap.trace ℂ _ (toLin' (W.val z).val)
    rw [trace_toLin'_eq, trace_toLin'_eq]
    exact h z.1.1 z.1.2 z.2
  obtain ⟨e⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    ((ss P.F P.E _).2 U) ((ss P.F P.E _).2 W) he
  exact ⟨HasParity.pull e.symm, HasParity.pull e⟩

end StarFieldModels

open StarFieldModels in
theorem starField : StarFieldStatement.{u,g,r,i,o,t,v,k} := by
  intro ss test V _ _ K B P M
  refine ⟨M.compatible, ?_⟩
  intro x p D T hP hparity hx hr hc hgood
  subst P
  have hc₀ := residual_co M.models p hx hr hc
  have hm (j) : (B.P p.residual).block j ∈ (B.P p.residual).blocks :=
    Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inr (Multiset.mem_map.mpr ⟨j, by simp, rfl⟩))))
  have hgl (w d a) :
      trace ((M.rep (p.gl T.j)).val ((w,d),a)).val =
        trace (D.factors.gl.val ((w,d),a)).val := by
    obtain ⟨z,rfl⟩ := T.field.move.surjective w
    have he : M.models.weil x.G x.field_eq z = T.field.move z :=
      Subtype.ext ((M.agrees x z).trans (T.field.agrees z).symm)
    simpa only [he] using (M.at_key x (p.gl T.j) z d a).symm.trans (T.gl z d a)
  let A : StarTensorData T := {
    block := fun j => M.block _ hr hc₀ _ (hm j)
    identifies := fun j w d a => by
      have he : M.models.weil p.residual.G p.residual.field_eq w = T.field₀.move w :=
        Subtype.ext ((M.agrees p.residual w).trans (T.field₀.agrees w).symm)
      exact (M.at_key p.residual _ w d a).trans (by rw [he]; rfl)
    ε := M.sign (B.P x).group
    goodSign := fun j => (M.good _ _).mp ((hparity _).mp ((B.P p.residual).good j))
    glSign := (M.good _ _).trans (parity_of_trace (P := D.factors.place T.base)
      ss _ _ hgl D.factors.action _) }
  obtain ⟨H, _, parity⟩ := test T A hx hr hc hc₀ hgood
  exact ⟨H, parity, ⟨Equiv.refl _⟩⟩

end Langlands.Endoscopy.CoTempered

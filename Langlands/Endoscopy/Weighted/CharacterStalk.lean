import Langlands.Endoscopy.Weighted.ArithmeticTwistTrace
import Langlands.Ngo.Nonstandard.StableFiber

/-! # Arithmetic stalks of character summands of compact cohomology -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.WeilTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Henniart.Laumon
open Langlands.GroupScheme GaloisPoint Langlands.Ngo.Nonstandard Langlands.Ngo.Counting
open Langlands.Geometry.Perverse Langlands.FiniteCharacter
open scoped CategoryTheory.MonObj
attribute [local instance 30000] adicDerived
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (G : CommGroupScheme (Spec (.of k)))
  {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (a : SchemeAction G.toGrp Y)
local notation "V" => compactGroup ℓ (Functor.obj (geometricBaseChange k (AlgebraicClosure k)) Y)

section Average
variable [LocallyOfFiniteType G.X.hom] [Fintype (componentGroup k G)]
  (κ : componentGroup k G →* (PadicAlgCl ℓ)ˣ) (s : componentGroup k G → geometricPoints k G)

/-- Component average on compact cohomology using lifts of the components. -/
def componentAverage (i : ℤ) : Module.End (PadicAlgCl ℓ) (V i) :=
  (Fintype.card (componentGroup k G) : PadicAlgCl ℓ)⁻¹ •
    ∑ b, (κ b : PadicAlgCl ℓ) • compactTranslation ℓ k G a i (s b⁻¹)

variable [Fact (ringChar k).Prime]

theorem componentAverage_isProj (hs : Function.RightInverse s (componentProjection k G)) (i : ℤ) :
    LinearMap.IsProj (compactCharacterSpace ℓ k G a (κ.comp (componentProjection k G)) i)
      (componentAverage ℓ G a κ s i) := by
  obtain ⟨ρ, hρ⟩ := (compactTranslationAction ℓ k G Y a i).2
  have hc := (pointComponents k G).1
  have hW : compactCharacterSpace ℓ k G a (κ.comp (componentProjection k G)) i = space ρ κ := by
    refine Eq.trans ?_ (hc.iInf_comp fun b => (ρ b).eigenspace (κ b : PadicAlgCl ℓ))
    exact iInf_congr fun p => congrArg (fun A : Module.End (PadicAlgCl ℓ) (V i) =>
      A.eigenspace (κ (componentProjection k G p) : PadicAlgCl ℓ)) (hρ p).1.symm
  have ht (b : componentGroup k G) : compactTranslation ℓ k G a i (s b) = ρ b := by
    rw [← (hρ (s b)).1, hs b]
  rw [hW]
  simp_rw [componentAverage, ht]
  exact projector_isProj ρ κ

end Average

variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] (x : X.left.finitePoints) (K : Db ℓ X.left)
  (χ : geometricPoints k G →* (PadicAlgCl ℓ)ˣ)
private local instance : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
private local instance : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
private local instance : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
local notation "H" => arithmeticStalk ℓ X x K

/-- The arithmetic stalk in each degree identifies with the simultaneous character
space by a map intertwining Frobenius after inclusion in compact cohomology. -/
def CharacterStalk : Prop :=
  ∀ i, ∃ e : (H i).carrier ≃ₗ[PadicAlgCl ℓ] compactCharacterSpace ℓ k G a χ i,
    ∀ v, (e ((H i).frobeniusEnd v)).val = compactFrobenius ℓ Y i (e v).val

/-- A splitting of the component average with Frobenius-equivariant inclusion
realizes the required character space. -/
theorem CharacterStalk.of_average [Fact (ringChar k).Prime] [LocallyOfFiniteType G.X.hom]
    [Fintype (componentGroup k G)] (κ : componentGroup k G →* (PadicAlgCl ℓ)ˣ)
    (s : componentGroup k G → geometricPoints k G) (hs : Function.RightInverse s (componentProjection k G))
    (h : ∀ i, ∃ (u : (H i).carrier →ₗ[PadicAlgCl ℓ] V i) (r : V i →ₗ[PadicAlgCl ℓ] (H i).carrier),
      Function.LeftInverse r u ∧ u.comp r = componentAverage ℓ G a κ s i ∧
      ∀ v, u ((H i).frobeniusEnd v) = compactFrobenius ℓ Y i (u v)) :
    CharacterStalk ℓ G a X x K (κ.comp (componentProjection k G)) := by
  intro i
  obtain ⟨u, r, hr, hu, hf⟩ := h i
  have hp := componentAverage_isProj ℓ G a κ s hs i
  rw [← hu] at hp
  let W := compactCharacterSpace ℓ k G a (κ.comp (componentProjection k G)) i
  have hm (v) : u v ∈ W := by
    have hv := hp.map_mem (u v)
    rwa [LinearMap.comp_apply, hr v] at hv
  let f := u.codRestrict W hm
  have hb : Function.Bijective f := by
    refine ⟨fun _ _ h' => hr.injective (congrArg Subtype.val h'), fun z => ?_⟩
    exact ⟨r z.val, Subtype.ext (hp.map_id _ z.property)⟩
  exact ⟨LinearEquiv.ofBijective f hb, hf⟩

variable {ℓ G a X x K χ}

theorem CharacterStalk.trace (h : CharacterStalk ℓ G a X x K χ)
    {F : CharacterOperators ℓ k G a χ} (hF : IsCharacterFrobenius ℓ k G a χ F)
    (y : X.hom.fieldPoints (FiniteField.galoisExtension k 1))
    (hy : y.1.base (IsLocalRing.closedPoint _) = x.1) :
    arithmeticTrace ℓ X 1 y K = Ngo.Counting.characterTrace ℓ k G a χ F := by
  have hd := X.hom.degreeOver_dvd_of_fieldPoints 1 y
  rw [hy] at hd
  rw [arithmeticTrace_eq_localPowerTrace ℓ X x K 1 y hy, Nat.eq_one_of_dvd_one hd, Nat.div_one]
  unfold localPowerTrace Ngo.Counting.characterTrace
  apply finsum_congr
  intro i
  obtain ⟨e, he⟩ := h i
  have hc : e.conj (H i).frobeniusEnd = (F i).toLinearMap := by
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    change e ((H i).frobeniusEnd (e.symm (e v))) = F i (e v)
    rw [e.symm_apply_apply]
    exact Subtype.ext ((he v).trans (hF i (e v)).symm)
  rw [pow_one, ← hc]
  exact congrArg ((i.negOnePow : ℤ) • ·) (LinearMap.trace_conj' _ e).symm

end Langlands.Endoscopy.Weighted.WeilTrace

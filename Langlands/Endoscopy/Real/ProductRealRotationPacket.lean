import Langlands.Endoscopy.Real.ProductRealRotationReindex
import Langlands.Endoscopy.Real.ProductRealRotationTransfer

/-! # A paired family of oriented discrete series in rotation coordinates -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open Weil.Archimedean Packet TorusCocycle SignBlock EllipticPlanes
open MeasureTheory RealReductive RealReductive.RealReductiveGroup CM Parameter
open scoped RealReductive

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {z : PairSigns m}
  {f : EllipticLift m χ} {hn : s.NO = 2 * (m + 1)} {hf : IsEllipticLift f}
  {k : s.I → ℕ} {C : Chamber s k} {a : Move s} {ι : Type*} [Fintype ι]
  (S : Presentation hn hf φ (C.exponent (unpermuted a)))
  (L : OrthogonalBlocks φ.toFull ι) (U : F.OrientedClasses.{u,v,w} μ φ ≃ RotationSigns z)

local notation "B" => L.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull L))

/-- Representatives of the oriented family with the relative signature pairing.
The equivalence `U` specifies the indexing, for example by `spectralSigns`. -/
def rotationPacket : PairedPacket (HilbertRepresentation.{v,w} G) B where
  Occ := (F.OrientedClasses.{u,v,w} μ φ)
  fintypeOcc := Fintype.ofEquiv _ U.symm
  label X := X.out.val
  pairing X := S.label L (U X)

theorem rotationPacket_series (X : (F.OrientedClasses.{u,v,w} μ φ)) :
    R.IsDiscreteSeriesModuloSplit μ 1 ((rotationPacket S L U).label X) := X.out.property.series

theorem rotationPacket_character (X : (F.OrientedClasses.{u,v,w} μ φ)) :
    IsRegularCharacterFunction ((rotationPacket S L U).label X) 1 μ (classCharacter X) := by
  have h := classCharacter_spec X.out
  rw [Quotient.out_eq] at h
  exact h

theorem rotationPacket_equivalent (X Y : (F.OrientedClasses.{u,v,w} μ φ)) :
    ((rotationPacket S L U).label X).IsEquivalent ((rotationPacket S L U).label Y) ↔ X = Y := by
  change (F.orientedSetoid μ φ).r X.out Y.out ↔ _
  rw [← Quotient.eq, Quotient.out_eq, Quotient.out_eq]

theorem rotationPacket_multiplicityFree : (rotationPacket S L U).MultiplicityFree := by
  intro X Y h
  apply (rotationPacket_equivalent S L U X Y).mp
  rw [h]
  exact ⟨ContinuousLinearEquiv.refl ℂ _, fun _ _ => rfl⟩

theorem rotationPacket_pairing_injective : Function.Injective (rotationPacket S L U).pairing :=
  (componentLabel_injective hf L S.E S.signs).comp U.injective

theorem rotationPacket_pairing_apply (X : (F.OrientedClasses.{u,v,w} μ φ)) (y : φ.dualCentralizer) :
    (rotationPacket S L U).pairing X (componentMap L (specialEquiv φ y)).toAdd =
      (rotationLabel (U X) (toRotationDual m (S.E.symm y)) : ℂ) :=
  S.label_apply L (U X) y

theorem rotationPacket_pairing_one (X : (F.OrientedClasses.{u,v,w} μ φ)) :
    (rotationPacket S L U).pairing X = 1 ↔ (U X).val = z := by
  let Y := U.symm ⟨z,rfl⟩
  have hy : U Y = ⟨z,rfl⟩ := U.apply_symm_apply _
  have ht : (rotationPacket S L U).pairing Y = 1 := by
    apply AddChar.ext
    intro x
    obtain ⟨y,h⟩ := ((componentMap_surjective L).comp (specialEquiv φ).surjective)
      (Multiplicative.ofAdd x)
    have hx : (componentMap L (specialEquiv φ y)).toAdd = x := congrArg Multiplicative.toAdd h
    rw [← hx, rotationPacket_pairing_apply, hy, rotationLabel_apply]
    change (signLabel m (z / z) _ : ℂ) = 1
    rw [div_self', map_one]
    rfl
  constructor
  · intro h
    have he : X = Y := rotationPacket_pairing_injective S L U (h.trans ht.symm)
    rw [he,hy]
  · intro h
    have he : X = Y := U.injective ((Subtype.ext h : U X = ⟨z,rfl⟩).trans hy.symm)
    exact he.symm ▸ ht

/-- The weighted sum as a function of the additive occurrence quotient. -/
def componentCharacter (x : B) (t : R.zeroGroup) : ℂ :=
  weightedCharacter (fun X : (F.OrientedClasses.{u,v,w} μ φ) => (rotationPacket S L U).pairing X x) t

theorem componentCharacter_sum (x : B) (t : R.zeroGroup) :
    componentCharacter S L U x t =
      ∑ X : (rotationPacket S L U).Occ, (rotationPacket S L U).pairing X x * classCharacter X t := by
  let _ : Fintype (F.OrientedClasses.{u,v,w} μ φ) := (rotationPacket S L U).fintypeOcc
  exact finsum_eq_sum_of_fintype _

theorem componentCharacter_apply (y : φ.dualCentralizer) (t : R.zeroGroup) :
    componentCharacter S L U (componentMap L (specialEquiv φ y)).toAdd t =
      weightedCharacter ((fun r => (rotationLabel r (toRotationDual m (S.E.symm y)) : ℂ)) ∘ U) t := by
  unfold componentCharacter
  congr 1
  funext X
  exact rotationPacket_pairing_apply S L U X y

theorem componentCharacter_congr {b : Move s}
    (T : Presentation hn hf φ (C.exponent (unpermuted b))) :
    componentCharacter S L U = componentCharacter T L U := by
  funext x t
  unfold componentCharacter
  congr 1
  funext X
  exact DFunLike.congr_fun (S.label_eq L T (U X)) x

/-- The quotient transform recovers each individual regular character. -/
theorem componentCharacter_inversion (X : (F.OrientedClasses.{u,v,w} μ φ)) (t : R.zeroGroup) :
    (∑ᶠ x : B, (rotationPacket S L U).pairing X x * componentCharacter S L U x t) /
      (2 : ℂ) ^ m = classCharacter X t := by
  let e : RotationDual m ≃ B :=
    (componentEquiv hf L S.E S.signs).toEquiv.trans Multiplicative.toAdd
  have he (Y : (F.OrientedClasses.{u,v,w} μ φ)) (u : RotationDual m) :
      (rotationPacket S L U).pairing Y (e u) = (rotationLabel (U Y) u : ℂ) := by
    change (rotationLabel (U Y) ((componentEquiv hf L S.E S.signs).symm
      (componentEquiv hf L S.E S.signs u)) : ℂ) = _
    rw [MulEquiv.symm_apply_apply]
  have h (u : RotationDual m) : componentCharacter S L U (e u) t =
      rotationTransform (fun r => classCharacter (U.symm r) t) u := by
    rw [componentCharacter,weightedCharacter,← finsum_comp_equiv U.symm,finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun r _ => by simp only [he, U.apply_symm_apply]
  rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
  simp only [he,h]
  rw [rotationTransform_inversion, U.symm_apply_apply]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

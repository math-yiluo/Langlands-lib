import Langlands.Endoscopy.Real.ProductRealRotationRecovery
import Mathlib.Data.Fin.Tuple.Sort

/-! # Reading the special occurrence pairing from an oriented support -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

attribute [local instance] RotationDatum.galoisAction
variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k}
  {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {f : EllipticLift m χ} {hf : IsEllipticLift f}

/-- Read the plane signs in increasing order of the absolute exponents. -/
def sortedSigns (hn : s.NO = 2 * (m + 1)) (z : PairSigns m) (ξ : Index s → ℤ) : RotationSigns z :=
  placementSigns hn z (Tuple.sort (Int.natAbs ∘ ξ), fun _ => false)

theorem Chamber.sort_exponent (C : Chamber s k) (a : Move s) :
    Tuple.sort (Int.natAbs ∘ C.exponent a) = a.1 := by
  have hs : StrictMono ((Int.natAbs ∘ C.exponent a) ∘ a.1) := by
    rw [C.natAbs_exponent,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    exact C.weight.strictMono
  exact (Tuple.eq_sort_iff.mpr ⟨hs.monotone,fun _ _ h he => ((hs h).ne he).elim⟩).symm

theorem Chamber.sortedSigns_exponent (C : Chamber s k) (hn : s.NO = 2 * (m + 1)) (z : PairSigns m)
    (a : Move s) : sortedSigns hn z (C.exponent a) = placementSigns hn z a := by
  rw [sortedSigns,C.sort_exponent]
  rfl

namespace SignBlock

/-- A centralizer presentation for an oriented exponent already in absolute weight order. -/
structure OrderedPresentation (hn : s.NO = 2 * (m + 1)) (φ : OrthogonalSection m χ) where
  ξ : Index s → ℤ
  oriented : OrientedSpectrum φ ξ
  ordered : StrictMono (Int.natAbs ∘ ξ)
  lift : EllipticLift m χ
  isLift : IsEllipticLift lift
  data : Presentation hn isLift φ ξ

namespace OrderedPresentation

variable {D : RealData s} {x : RealSum} (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (ha : OrientedSpectrum φ (C.exponent a))

include h hx ha in
theorem nonempty (hn : s.NO = 2 * (m + 1)) : Nonempty (OrderedPresentation hn φ) := by
  have ho := ha.unpermuted h hx
  obtain ⟨_,f,hf,_⟩ := show OrientedSpectrum φ (C.exponent (unpermuted a)) from ho
  have hs : StrictMono (Int.natAbs ∘ C.exponent (unpermuted a)) := by
    rw [C.natAbs_unpermuted]
    exact C.weight.strictMono
  exact ⟨_,ho,hs,f,hf,Classical.choice (Presentation.nonempty hn hf ho hs.injective)⟩

variable (T : OrderedPresentation hn φ) (S : Presentation hn hf φ (C.exponent (unpermuted a)))
  {ι : Type*} [Fintype ι] (B : OrthogonalBlocks φ.toFull ι)

/-- Attach a relative character using the ordered presentation alone. -/
def label (r : RotationSigns z) : AddChar (B.family.SOEven (orthogonalBlockCentralizer φ.toFull B).1) ℂ :=
  componentLabel T.isLift B T.data.E T.data.signs r

include h hx ha in
theorem signs_eq : T.data.E = S.E := by
  obtain ⟨ξ,hξ,hs,g,hg,T⟩ := T
  have hg' := hf.unique hg
  subst g
  obtain ⟨v,rfl⟩ := (ha.iff_move h hx ξ).mp hξ
  have hp : v.val.1 = Equiv.refl _ :=
    (C.sort_exponent v.val).symm.trans (Tuple.sort_eq_refl_iff_monotone.mpr hs.monotone)
  apply MulEquiv.ext
  intro u
  have he := S.reindex_move T u
  rw [pushSigns_unpermuted, show pushSigns hn v.val u = u from
    (chamberSigns_comp_iff hn v.val u u).mp (by rw [hp]; rfl)] at he
  exact he

include h hx ha in
theorem label_eq (r : RotationSigns z) : T.label B r = S.label B r := by
  apply AddChar.ext
  intro i
  obtain ⟨y,hy⟩ := ((componentMap_surjective B).comp (specialEquiv φ).surjective)
    (Multiplicative.ofAdd i)
  have hi : (componentMap B (specialEquiv φ y)).toAdd = i := congrArg Multiplicative.toAdd hy
  have he := componentLabel_apply T.isLift B T.data.E T.data.signs r (T.data.E.symm y)
  rw [T.data.E.apply_symm_apply] at he
  rw [← hi,label,he,S.label_apply,signs_eq h hx ha T S]

end OrderedPresentation
end SignBlock

namespace Frame

universe u v w r p
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)
  {F : Frame R 𝔥 P s} (hind : LinearIndependent ℝ F.form)
  {μ : Measure R.zeroGroup}

theorem exists_supportExponent (X : F.OrientedClasses.{u,v,w} μ φ) :
    ∃ ξ : Index s → ℤ, OrientedSpectrum φ ξ ∧ F.weightLift ξ ∈ (F.classSupport μ φ X).val := by
  induction X using Quotient.inductionOn with
  | _ π => exact π.property

/-- Signature of an oriented class computed using a weight occurring in its support. -/
def supportSigns (hn : s.NO = 2 * (m + 1)) (z : PairSigns m) (X : F.OrientedClasses.{u,v,w} μ φ) :
    RotationSigns z := sortedSigns hn z (exists_supportExponent X).choose

variable {ι : Type p} [Fintype ι] (B : OrthogonalBlocks φ.toFull ι)
local notation "Ω" => B.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull B))

/-- The relative character for fixed frame, signature and occurrence coordinates. -/
def supportPairing (hn : s.NO = 2 * (m + 1)) (z : PairSigns m)
    (ho : Nonempty (OrderedPresentation hn φ)) (X : F.OrientedClasses.{u,v,w} μ φ) : AddChar Ω ℂ :=
  (Classical.choice ho).label B (supportSigns hn z X)

variable [PreconnectedSpace (R.cartanSubgroup 𝔥)] [μ.IsHaarMeasure] {D : RealData.{r} s} {x : RealSum}
  (h : MatchesOrthogonal x φ) (hx : Discrete D x k) (ha : OrientedSpectrum φ (C.exponent a))
  {d : ℝˣ} {e : Chart d z} (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (S : Presentation hn hf φ (C.exponent (unpermuted a)))

theorem spectralSigns_of_mem (X : F.OrientedClasses.{u,v,w} μ φ) {ξ : Index s → ℤ}
    (hξ : OrientedSpectrum φ ξ) (hm : F.weightLift ξ ∈ (F.classSupport μ φ X).val) :
    spectralSigns hc ht hP hind h hx ha M E X = sortedSigns hn z ξ := by
  obtain ⟨v,rfl⟩ := (ha.iff_move h hx ξ).mp hξ
  let Y := placementClass.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha v
  have hY : F.weightLift (C.exponent v.val) ∈ (F.classSupport μ φ Y).val :=
    classPartition_mem hc ht hP hind h hx (ha.moveEquiv h hx v)
  have he : X = Y := classSupport_injective_of_connectedCartan hc ht hP
    (Subtype.ext ((F.classSupport μ φ X).property.eq_of_mem hc ht hP
      (F.classSupport μ φ Y).property hind h hx hm hY))
  rw [he,C.sortedSigns_exponent]
  exact spectralSigns_placementClass hc ht hP hind h hx ha M E v

theorem spectralSigns_eq_supportSigns (X : F.OrientedClasses.{u,v,w} μ φ) :
    spectralSigns hc ht hP hind h hx ha M E X = supportSigns hn z X :=
  spectralSigns_of_mem hc ht hP hind h hx ha M E X (exists_supportExponent X).choose_spec.1
    (exists_supportExponent X).choose_spec.2

include hc ht hP hind h hx ha M E in
theorem supportSigns_bijective :
    Function.Bijective (fun X : F.OrientedClasses.{u,v,w} μ φ => supportSigns hn z X) := by
  rw [← funext (spectralSigns_eq_supportSigns.{u,v,w,r} (μ := μ) hc ht hP hind h hx ha M E)]
  exact Equiv.bijective _

/-- All choices of ordered weights, placement, model, complex chart and presentation give this row. -/
theorem rotationPairing_eq_supportPairing (ho : Nonempty (OrderedPresentation hn φ))
    (X : F.OrientedClasses.{u,v,w} μ φ) :
    rotationPairing hc ht hP hind h hx ha M E S B X = supportPairing B hn z ho X := by
  rw [rotationPairing,spectralSigns_eq_supportSigns,supportPairing]
  exact (OrderedPresentation.label_eq h hx ha (Classical.choice ho) S B _).symm

include hc ht hP hind h hx ha M E in
/-- Evaluate with any oriented exponent in the support and any ordered presentation. -/
theorem supportPairing_of_mem (ho : Nonempty (OrderedPresentation hn φ))
    (X : F.OrientedClasses.{u,v,w} μ φ) {ξ : Index s → ℤ}
    (hξ : OrientedSpectrum φ ξ) (hm : F.weightLift ξ ∈ (F.classSupport μ φ X).val)
    (T : OrderedPresentation hn φ) :
    supportPairing B hn z ho X = T.label B (sortedSigns hn z ξ) := by
  obtain ⟨S⟩ := Presentation.nonempty hn T.isLift (ha.unpermuted h hx)
    (by rw [C.natAbs_unpermuted]; exact C.weight.injective)
  rw [← rotationPairing_eq_supportPairing hc ht hP hind B h hx ha M E S,
      rotationPairing,spectralSigns_of_mem hc ht hP hind h hx ha M E X hξ hm]
  exact (OrderedPresentation.label_eq h hx ha T S B _).symm

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan

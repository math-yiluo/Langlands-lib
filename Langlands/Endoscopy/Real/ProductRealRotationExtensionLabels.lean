import Langlands.Endoscopy.Real.ProductRealRotationFullSigns
import Langlands.Endoscopy.Real.RealEllipticLabelProof

/-! # Opposite components and the twisted packet coefficients -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open EllipticCorner (alternating)
open EllipticConnected (halfDim)
open EllipticSliced (tuple characterTerm)

variable {s : Shape} {m : ℕ} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {n : ℕ} {z t : PairSigns m}
  {d : ℝˣ} (e : Chart d z) (B : OrthogonalBlocks φ.toFull (Fin n))
  (ho : Nonempty (OrderedPresentation hn φ)) (Y : FullSigns hn φ C)

/-- The portion with assignment `y`, evaluated on the specified torus component. -/
def extendedEntry (t : PairSigns m) (u : CompactElliptic m) (y : PairSigns m)
    {b : EvenOrthogonal.Half m → ℕ} (T : EllipticExtension b) (a : ℤˣ) : ℂ :=
  (-1 : ℂ) ^ halfDim m * ∑ w : SignedOrder m, if w.pullSigns t = y then
    (T.val ⟨w.pullCircle u,a⟩).val / EllipticDenominator.product (tuple u w) else 0

theorem extendedEntry_eq (u : CompactElliptic m) (y : PairSigns m)
    {b : EvenOrthogonal.Half m → ℕ} (T : EllipticExtension b) (a : ℤˣ) :
    extendedEntry t u y T a = (T.component a).val * twistedEntry t b u y := by
  rw [extendedEntry,twistedEntry,mul_left_comm (T.component a).val,
    Finset.mul_sum _ _ (T.component a).val]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  split
  · rw [T.evaluate,Units.val_mul,characterTerm,mul_comm _ (T.component a).val,mul_div_assoc]
  · rw [mul_zero]

private theorem opposite_of_matches {H : Type*} [Group H] {p : H →* PairSigns m} {q : H →* ℤˣ}
    {y : PairSigns m} {j : Fin m → ℕ} {E : ComponentExtension q (kernelLabel p q y) ≃
      EllipticExtension (stableWeight j - torusRho m)}
    (hE : MatchesLabel p q y j E) (ρ : ComponentExtension q (kernelLabel p q y))
    (g : H) {r : PairSigns m} {a : ℤˣ} (hp : p g = r) (hq : q g = a) :
    (ρ.val g).val * ((E ρ).component a⁻¹).val = (signLabel m y r).val := by
  have he := hE ρ g 1
  rw [hp,hq,EllipticExtension.evaluate,map_one,one_mul,mul_one] at he
  exact congrArg Units.val he

namespace Frame

universe p v w
variable {A : Type p} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
local notation "q" => parameterComponent φ.toFull
local notation "b₀" => stableWeight (C.descending hn) - torusRho m

/-- Relative signs on the kernel of the parameter component homomorphism. -/
def extensionLabel (Y : FullSigns hn φ C) (z : PairSigns m) (X : F.OrientedClasses.{p,v,w} μ φ) :
    (parameterComponent φ.toFull).ker →* ℂˣ :=
  kernelLabel Y.proj (parameterComponent φ.toFull) ((supportSigns hn z X).val / alternating m)

variable (X : F.OrientedClasses.{p,v,w} μ φ)

theorem extensionLabel_independent (Z : FullSigns hn φ C) :
    extensionLabel Y z X = extensionLabel Z z X := by
  unfold extensionLabel FullSigns.proj
  rw [Y.equiv_unique Z]

local notation "L" => ComponentExtension q (extensionLabel Y z X)

theorem extensionLabel_apply (r : PairSigns m) :
    ((extensionLabel Y z X ⟨Y.equiv (r,1),Y.component (r,1)⟩) : ℂ) =
      alternatingPairing e B ho X (supportComponent B ho (toRotationDual m r)) := by
  rw [alternatingPairing_component,rotationLabel_apply]
  change (signLabel m _ (Y.proj (Y.equiv (r,1)))).val = _
  rw [Y.proj_apply]
  rfl

variable {D : RealData s} {x : RealSum} (h : MatchesOrthogonal x φ) (hx : Discrete D x k)

include h hx in
theorem extensionLabel_kernel (ι : specialParameterCentralizer φ.toFull ≃* (q).ker)
    (hι : ∀ y, (ι y).val.val = y.val.val) (y : specialParameterCentralizer φ.toFull) :
    ((extensionLabel Y z X (ι y)) : ℂ) = alternatingPairing e B ho X (componentMap B y).toAdd := by
  obtain ⟨r,rfl⟩ := (Y.data.E.trans (specialEquiv φ)).surjective y
  have hh : ι (specialEquiv φ (Y.data.E r)) = ⟨Y.equiv (r,1),Y.component (r,1)⟩ :=
    Subtype.ext (Subtype.ext ((hι _).trans (Y.equiv_one r).symm))
  have ha : OrientedSpectrum φ (C.exponent (1,fun _ => false)) :=
    ⟨hn,Y.lift,Y.isLift,Y.data.g,Y.data.transport⟩
  rw [MulEquiv.trans_apply,hh,extensionLabel_apply e B ho Y X,
    supportComponent_apply B ho h hx ha Y.data r]

theorem extension_existsUnique : ∃! T : L ≃ EllipticExtension b₀,
    MatchesLabel Y.proj q ((supportSigns hn z X).val / alternating m) (C.descending hn) T :=
  (realEllipticLabel Y.proj q Y.proj_prod).2 _ _

/-- The matching elliptic torus extension for each extension of the packet row. -/
def extensionEquiv (Y : FullSigns hn φ C) (z : PairSigns m) (X : F.OrientedClasses.{p,v,w} μ φ) :
    ComponentExtension (parameterComponent φ.toFull) (extensionLabel Y z X) ≃
      EllipticExtension (stableWeight (C.descending hn) - torusRho m) :=
  (extension_existsUnique (z := z) Y X).exists.choose

local notation "T" => extensionEquiv Y z X

theorem extensionEquiv_matches :
    MatchesLabel Y.proj q ((supportSigns hn z X).val / alternating m) (C.descending hn) T :=
  (extension_existsUnique (z := z) Y X).exists.choose_spec

theorem extensionEquiv_pairing {P : EllipticPairing.Pairing m} (hP : EllipticPairing.Normalized P) :
    MatchesPairing P Y.proj q ((supportSigns hn z X).val / alternating m) (C.descending hn) T :=
  (matchesPairing_iff hP).mpr (extensionEquiv_matches Y X)

theorem extensionEquiv_twist (ρ : L) (ν : ℤˣ →* ℂˣ) (u : CompactElliptic m) (a : ℤˣ) :
    (T (ρ.twist ν)).val ⟨u,a⟩ = (T ρ).val ⟨u,a⟩ * ν a :=
  (extensionEquiv_matches (z := z) Y X).twist (fun a => ⟨Y.equiv (1,a),Y.component (1,a)⟩) ρ ν u a

theorem opposite_component (ρ : L) (r : PairSigns m) (a : ℤˣ) :
    (ρ.val (Y.equiv (r,a))).val * ((T ρ).component a⁻¹).val =
      alternatingPairing e B ho X (supportComponent B ho (toRotationDual m r)) := by
  rw [alternatingPairing_component,rotationLabel_apply]
  exact opposite_of_matches (extensionEquiv_matches (z := z) Y X) ρ (Y.equiv (r,a))
    (Y.proj_apply (r,a)) (Y.component (r,a))

theorem opposite_entry (ρ : L) (r : PairSigns m) (a : ℤˣ) (u : CompactElliptic m) :
    (ρ.val (Y.equiv (r,a))).val * extendedEntry t u (supportSigns hn z X).val (T ρ) a⁻¹ =
      alternatingPairing e B ho X (supportComponent B ho (toRotationDual m r)) *
        twistedValue hn z t b₀ u X := by
  rw [extendedEntry_eq,← mul_assoc,opposite_component e B ho Y X]
  rfl

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan

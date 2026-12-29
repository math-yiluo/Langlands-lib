import Langlands.Endoscopy.Real.ProductRealRotationOrthogonalLabels
import Langlands.Endoscopy.Real.ProductRealRotationTraceIndependence

/-! # Determining the reference lifts from the twisted traces -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {α : ℤˣ →* MulAut G} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  (X : F.OrientedClasses.{u,v,w} μ φ) (U V : UnitaryLift α X.out.val)

/-- Product on two tests, independent of the choice of lift on the negative component. -/
def traceProduct (X : F.OrientedClasses.{u,v,w} μ φ) (U : UnitaryLift α X.out.val)
    (f g : TestFunction R 1) : ℂ := orientedTrace X U (-1) f * orientedTrace X U (-1) g

variable (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)

include hc ht in
theorem traceProduct_independent : traceProduct X U = traceProduct X V := by
  obtain ⟨ν,hν⟩ := (U.twistEquiv (oriented_discreteTerm X).irreducible
    ((oriented_discreteTerm X).unitary (compact_zeroGroup hc ht))).surjective V
  change U.twist ν = V at hν
  subst V
  funext f g
  rw [traceProduct,traceProduct,orientedTrace_twist,orientedTrace_twist,mul_mul_mul_comm,
    ← Units.val_mul,← map_mul,Int.units_mul_self,map_one,Units.val_one,one_mul]

variable [μ.IsHaarMeasure]

include hc ht in
theorem orientedTrace_injective : Function.Injective (fun U : UnitaryLift α X.out.val =>
    orientedTrace X U (-1)) := by
  intro W W' h
  obtain ⟨ν,hν⟩ := (W.twistEquiv (oriented_discreteTerm X).irreducible
    ((oriented_discreteTerm X).unitary (compact_zeroGroup hc ht))).surjective W'
  change W.twist ν = W' at hν
  subst W'
  obtain ⟨f,hf⟩ := exists_orientedTrace_ne_zero hc ht X W (-1)
  have h₀ := congrFun h f
  change orientedTrace X W (-1) f = orientedTrace X (W.twist ν) (-1) f at h₀
  rw [orientedTrace_twist] at h₀
  have hv : (ν (-1)).val = 1 := mul_right_cancel₀ hf (h₀.symm.trans (one_mul _).symm)
  symm
  apply (W.twist_eq_iff _ _).mpr
  intro p x
  rcases Int.units_eq_one_or p.right with r|r <;> simp [r,hv]

include hc ht in
theorem existsUnique_orientedTrace_iff (b : TestFunction R 1 → ℂ) :
    (∃! W : UnitaryLift α X.out.val, ∀ f, orientedTrace X W (-1) f = b f) ↔
      ∀ f g, traceProduct X U f g = b f * b g := by
  constructor
  · rintro ⟨W,hW,_⟩ f g
    rw [traceProduct_independent X U W hc ht,traceProduct,hW,hW]
  · intro h
    have uniq (W : UnitaryLift α X.out.val) (hw : ∀ f, orientedTrace X W (-1) f = b f) :
        ∃! V : UnitaryLift α X.out.val, ∀ f, orientedTrace X V (-1) f = b f :=
      ⟨W,hw,fun V hv => orientedTrace_injective X hc ht ((funext hv).trans (funext hw).symm)⟩
    obtain ⟨f,hf⟩ := exists_orientedTrace_ne_zero hc ht X U (-1)
    have hs : orientedTrace X U (-1) f ^ 2 = b f ^ 2 := by
      rw [sq,sq]
      exact h f f
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hh|hh
    · apply uniq U
      intro g
      apply mul_left_cancel₀ hf
      rw [← traceProduct,h,hh]
    · let ν := Units.map (Int.castRingHom ℂ).toMonoidHom
      have hν : (ν (-1)).val = -1 := by simp [ν]
      apply uniq (U.twist ν)
      intro g
      rw [orientedTrace_twist,hν,neg_one_mul]
      apply mul_left_cancel₀ hf
      rw [mul_neg,← traceProduct,h,hh,neg_mul]

variable {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  {Y : FullSigns hn φ C} {n : ℕ} {d : ℝˣ} {e : Chart d z} (B : OrthogonalBlocks φ.toFull (Fin n))
  (ho : Nonempty (OrderedPresentation hn φ)) (ρ : RowExtensions.{u,v,w} F μ Y z)
  (hs : Function.Bijective (fun X : F.OrientedClasses.{u,v,w} μ φ => supportSigns hn z X))

include hc ht e B ho hs in
/-- The same lift in each row must work for all tests. -/
theorem existsUnique_traceTransform_iff (W : F.RowLifts.{u,v,w} μ φ α)
    (b : TestFunction R 1 → F.OrientedClasses.{u,v,w} μ φ → ℂ) :
    (∃! V : F.RowLifts.{u,v,w} μ φ α, ∀ f t, traceTransform V ρ (-1) f t =
      alternatingTransform e B ho (b f) (supportComponent B ho (toRotationDual m t))) ↔
      ∀ X f g, traceProduct X (W X) f g = b f X * b g X := by
  have hV (V : F.RowLifts.{u,v,w} μ φ α) :
      (∀ f t, traceTransform V ρ (-1) f t =
        alternatingTransform e B ho (b f) (supportComponent B ho (toRotationDual m t))) ↔
        ∀ X f, orientedTrace X (V X) (-1) f = b f X := by
    rw [show (∀ X f, orientedTrace X (V X) (-1) f = b f X) ↔
      (∀ f X, orientedTrace X (V X) (-1) f = b f X) from forall_comm]
    exact forall_congr' fun f => by
      simpa only [inv_neg,inv_one] using traceTransform_iff (e := e) B ho V ρ (-1) f hs (b f)
  rw [existsUnique_congr hV]
  constructor
  · rintro ⟨V,hV,_⟩ X f g
    rw [traceProduct_independent X (W X) (V X) hc ht,traceProduct,hV,hV]
  · intro h
    have he (X) := (existsUnique_orientedTrace_iff X (W X) hc ht (fun f => b f X)).mpr (h X)
    choose V hV using fun X => (he X).exists
    exact ⟨V,hV,fun V' hV' => funext fun X => (he X).unique (hV' X) (hV X)⟩

include hc ht e B ho in
/-- At one fixed dual sign, varying the test detects every reference lift. -/
theorem traceTransform_injective [Finite (F.OrientedClasses.{u,v,w} μ φ)] (t : PairSigns m) :
    Function.Injective (fun W : F.RowLifts.{u,v,w} μ φ α => fun f => traceTransform W ρ (-1) f t) := by
  classical
  let := Fintype.ofFinite (F.OrientedClasses.{u,v,w} μ φ)
  intro W V h
  have hex (X) : ∃ ν, (W X).twist ν = V X :=
    ((W X).twistEquiv (oriented_discreteTerm X).irreducible
      ((oriented_discreteTerm X).unitary (compact_zeroGroup hc ht))).surjective (V X)
  choose ν hν using hex
  let w (X : F.OrientedClasses.{u,v,w} μ φ) :=
    alternatingPairing e B ho X (supportComponent B ho (toRotationDual m t))
  have hw (X) : w X ≠ 0 := by
    dsimp only [w]
    rw [alternatingPairing_component]
    exact Units.ne_zero _
  funext X
  obtain ⟨f,hf⟩ := orientedTrace_interpolate hc ht W (-1) Finset.univ
    (fun i => if i.val = X then 1 else 0)
  have hf' (i) : orientedTrace i (W i) (-1) f = if i = X then 1 else 0 := hf ⟨i,Finset.mem_univ _⟩
  have h₀ := congrFun h f
  change traceTransform W ρ (-1) f t = traceTransform V ρ (-1) f t at h₀
  simp only [traceTransform_eq (e := e) B ho,inv_neg,inv_one,alternatingTransform,
    finsum_eq_sum_of_fintype,← hν,orientedTrace_twist,hf',mul_ite,mul_zero,mul_one,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h₀
  have h1 : (ν X (-1)).val = 1 := mul_left_cancel₀ (hw X) (h₀.symm.trans (mul_one _).symm)
  apply orientedTrace_injective X hc ht
  funext g
  simp only [← hν,orientedTrace_twist,h1,one_mul]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

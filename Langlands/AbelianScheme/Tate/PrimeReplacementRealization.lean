import Langlands.AbelianScheme.Tate.PrimeReplacementLattice
import Langlands.AbelianScheme.Tate.CommensurableInvariantLatticeRealizationProof
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.AbelianScheme.Tate.RationalPrimeHom
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationFibreAffine
import Langlands.AlgebraicGeometry.Picard.ProperFibreAmpleAffineOpenProof
import Langlands.AlgebraicGeometry.SmoothConnectedRelativeDimensionProof

/-! # Realization of a monodromy-invariant prime Tate lattice -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

namespace Langlands.AbelianScheme.Tate

open Global Langlands.AlgebraicGeometry.FiniteEtale
open GroupScheme.Tate (Index)

variable {S : Scheme.{u}} (A : AbelianScheme S) (p : ℕ) [Fact p.Prime]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)

local notation "T" => Over.mk s
local notation "primeImage" => GroupScheme.Tate.PrimeAdic.integralImage A.toGrp T p

/-- The actual prime Tate image is a finitely generated spanning lattice
at a geometric point of a connected base on which the prime is invertible. -/
theorem primeIntegralImage_isLattice [ConnectedSpace S] (hp : IsUnit (p : Γ(S, ⊤))) :
    Submodule.IsLattice ℚ_[p] primeImage := by
  have : ConnectedSpace A.X.left :=
    GeometricallyConnected.connectedSpace A.X.hom (Scheme.Hom.isOpenMap A.X.hom)
  obtain ⟨g, hg⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
    _ _ A.X.hom inferInstance inferInstance
  obtain ⟨⟨b⟩, _, _⟩ := PrimeAdic.geometricPrimeAdicRank S A g hg p hp Ω s
  let : Module.Finite ℤ_[p] (PrimeAdic.Integral A T p) :=
    Module.Finite.of_surjective b.toLinearMap b.surjective
  constructor
  · rw [GroupScheme.Tate.PrimeAdic.integralImage, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  · rw [eq_top_iff]
    intro x hx
    clear hx
    change x ∈ Submodule.span ℚ_[p] (primeImage : Set (PrimeAdic.Rational A T p))
    induction x using TensorProduct.inductionOn with
    | tmul c y =>
      have hy : PrimeAdic.toRational A T p y ∈ primeImage := ⟨y, rfl⟩
      have hy' : PrimeAdic.toRational A T p y ∈
          Submodule.span ℚ_[p] (primeImage : Set (PrimeAdic.Rational A T p)) :=
        Submodule.subset_span hy
      have hc := (Submodule.span ℚ_[p] (primeImage : Set (PrimeAdic.Rational A T p))).smul_mem c hy'
      change c • ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] y) ∈ _ at hc
      rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hc
    | add x y hx hy => exact Submodule.add_mem _ hx hy

/-- An abelian scheme with a rational isomorphism identifying its full
integral Tate image with the lattice having the prescribed prime
component and the original away component. -/
structure PrimeReplacementRealization (h : RationalProfiniteIntegerAdeleComparison)
    (L : Submodule ℤ_[p] (PrimeAdic.Rational A T p)) where
  abelian : AbelianScheme S
  iso : Rationalization.of abelian ≅ Rationalization.of A
  identifies : ∀ w : RationalFull A T, w ∈ primeReplacementLattice A p h T L ↔
    ∃ x : GroupScheme.Tate.Full abelian.toGrp T,
      rationalHomMap T (fun _ => True) iso.hom
        (GroupScheme.Tate.toRational abelian.toGrp T (fun _ => True) x) = w

variable (h : RationalProfiniteIntegerAdeleComparison)
  (L : Submodule ℤ_[p] (PrimeAdic.Rational A (Over.mk s) p))

omit [IsAlgClosed Ω] in
/-- The resulting rational isomorphism carries the prime integral Tate
image onto the prescribed prime submodule. -/
theorem PrimeReplacementRealization.identifiesPrime (R : PrimeReplacementRealization A p s h L)
    (w : PrimeAdic.Rational A T p) :
    w ∈ L ↔ ∃ z : PrimeAdic.Integral R.abelian T p,
      PrimeAdic.rationalHomMap T p R.iso.hom (PrimeAdic.toRational R.abelian T p z) = w := by
  let e := GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv A.toGrp T p
  let eInt := GroupScheme.Tate.PrimeComparison.integralPrimeAwayEquiv R.abelian.toGrp T p
  constructor
  · intro hw
    let wFull := e.symm (w, 0)
    have he : e wFull = (w, 0) := e.apply_symm_apply _
    have hL : wFull ∈ primeReplacementLattice A p h T L := by
      rw [mem_primeReplacementLattice]
      change (e wFull).1 ∈ L ∧ (e wFull).2 ∈ _
      rw [he]
      exact ⟨hw, Submodule.zero_mem _⟩
    obtain ⟨z, hz⟩ := (R.identifies wFull).mp hL
    refine ⟨GroupScheme.Tate.PrimeComparison.fullToPrime R.abelian.toGrp T p z, ?_⟩
    have hz' := congrArg (PrimeComparison.rationalFullToPrime A T p) hz
    rw [PrimeComparison.rationalFullToPrime_homMap] at hz'
    have hp := GroupScheme.Tate.PrimeComparison.rationalToPrime_toRational R.abelian.toGrp T
      (fun _ => True) p (fun _ => trivial) z
    change PrimeComparison.rationalFullToPrime R.abelian T p
      (GroupScheme.Tate.toRational R.abelian.toGrp T (fun _ => True) z) = _ at hp
    rw [hp] at hz'
    exact hz'.trans (congrArg Prod.fst he)
  · rintro ⟨z, hz⟩
    let zFull := eInt.symm (z, 0)
    have he : GroupScheme.Tate.PrimeComparison.fullToPrime R.abelian.toGrp T p zFull = z :=
      congrArg Prod.fst (eInt.apply_symm_apply (z, 0))
    let wFull := rationalHomMap T (fun _ => True) R.iso.hom
      (GroupScheme.Tate.toRational R.abelian.toGrp T (fun _ => True) zFull)
    have hw := (mem_primeReplacementLattice A p h T L wFull).mp
      ((R.identifies wFull).mpr ⟨zFull, rfl⟩)
    have hw' : PrimeComparison.rationalFullToPrime A T p wFull ∈ L := hw.1
    dsimp only [wFull] at hw'
    rw [PrimeComparison.rationalFullToPrime_homMap] at hw'
    have hp := GroupScheme.Tate.PrimeComparison.rationalToPrime_toRational R.abelian.toGrp T
      (fun _ => True) p (fun _ => trivial) zFull
    change PrimeComparison.rationalFullToPrime R.abelian T p
      (GroupScheme.Tate.toRational R.abelian.toGrp T (fun _ => True) zFull) =
        PrimeAdic.toRational R.abelian T p
          (GroupScheme.Tate.PrimeComparison.fullToPrime R.abelian.toGrp T p zFull) at hp
    rwa [hp, he, hz] at hw'

variable [IsLocallyNoetherian S] [ConnectedSpace S] [CharZero Ω]
  (hs : ∀ Y : Cover S, Finite (Fiber s Y))
  (htor : TorsionFiniteEtaleStatement.{u})
  (hu : ∀ n : Index (fun _ => True), IsUnit (n.val : Γ(S, ⊤)))
  [Submodule.IsLattice ℚ_[p] L]

local notation "primeHu" => fun n =>
  hu (TateTwist.Divisibility.primePowerIndex (fun _ => True) p (fun _ => trivial) n)

/-- Realize a monodromy-invariant prime lattice by the full Tate lattice
realization, keeping the away image fixed. -/
def realizePrimeReplacementLattice
    (hfib : ∀ (F : Finset A.X.left) (t : S), (∀ x ∈ F, A.X.hom x = t) →
      ∃ V : A.X.left.Opens, IsAffineOpen V ∧ ∀ x ∈ F, x ∈ V)
    (hL : ∀ (g : FundamentalGroup s hs) (x : PrimeAdic.Rational A T p),
      PrimeAdic.rationalTransport htor A p primeHu g.asIso x ∈ L ↔ x ∈ L) :
    PrimeReplacementRealization A p s h L := by
  have hp := hu ⟨p, (Fact.out : p.Prime).pos, trivial⟩
  letI := primeIntegralImage_isLattice A p s hp
  let M := primeReplacementLattice A p h T L
  have hM (g : FundamentalGroup s hs) (x : RationalFull A T) :
      rationalMonodromy s hs htor A (fun _ => True) hu g x ∈ M ↔ x ∈ M :=
    primeReplacementLattice_transport_iff A p h htor hu g.asIso L L (hL g) x
  have hr := commensurableInvariantLatticeRealization htor h S hu Ω s hs A hfib M hM
    (primeReplacementLattice_exists_integerBounds A p h T L)
  exact ⟨hr.choose, hr.choose_spec.choose, hr.choose_spec.choose_spec⟩

open Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.AlgebraicGeometry.Picard

/-- For a polarized abelian scheme the fibre-affineness input to the
prime lattice realization follows from the polarization. -/
def realizePolarizedPrimeReplacementLattice
    (P : Prerequisites.{u}) (W : DualWitness A)
    (lam : A ⟶ W.dual P) (hlam : W.IsPolarization P lam)
    (hL : ∀ (g : FundamentalGroup s hs) (x : PrimeAdic.Rational A T p),
      PrimeAdic.rationalTransport htor A p primeHu g.asIso x ∈ L ↔ x ∈ L) :
    PrimeReplacementRealization A p s h L :=
  realizePrimeReplacementLattice A p s h L hs htor hu
    (W.forall_finset_fibre_affine P properFibreAmpleAffineOpen lam hlam) hL

end Langlands.AbelianScheme.Tate

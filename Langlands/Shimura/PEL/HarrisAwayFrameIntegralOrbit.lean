import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFramePath
import Langlands.Shimura.PEL.ScalarExtensionRegular
import Langlands.AbelianScheme.Tate.AwayPlaceCoordinates

/-! # Away frames with a prescribed integral image and the away levels they define -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u v w

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.Global.PrimeToFiniteAdeleCoordinates

variable (p : ℕ) {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The integral away source of a lattice `L`: the vectors of `𝔸^p ⊗ V` whose `ℓ`-adic
coordinate lies in the `ℤ_ℓ`-span of `L` at every retained place. -/
def awayIntegralSource (L : Submodule ℤ V) : AddSubgroup (PrimeToFiniteAdeles p ⊗[ℚ] V) :=
  ⨅ v : PrimeToFinitePlace p,
    (Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
      (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] V 1) L).toAddSubgroup.comap
        (padicEvalTensor p v).toAddMonoidHom

theorem mem_awayIntegralSource (L : Submodule ℤ V) (x : PrimeToFiniteAdeles p ⊗[ℚ] V) :
    x ∈ awayIntegralSource p L ↔ ∀ v : PrimeToFinitePlace p,
      padicEvalTensor p v x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] V 1) L := by
  simp only [awayIntegralSource, AddSubgroup.mem_iInf, AddSubgroup.mem_comap,
    LinearMap.toAddMonoidHom_coe, Submodule.mem_toAddSubgroup]

end Langlands.Global.PrimeToFiniteAdeleCoordinates

namespace Langlands.GroupScheme.Tate.AwayPlace

open Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] (T : Over S) (p : ℕ)

/-- The integral part of the rational away Tate module, read off from the `ℓ`-adic
coordinates: the elements whose coordinate at every retained place lies in the image of the
integral `ℓ`-adic Tate module. -/
def awayIntegralImage : AddSubgroup (RationalAway G T p) :=
  ⨅ v : PrimeToFinitePlace p,
    (PrimeAdic.integralImage G T (placePrime p v)).toAddSubgroup.comap
      (tateEval G T p v).toAddMonoidHom

theorem mem_awayIntegralImage (z : RationalAway G T p) :
    z ∈ awayIntegralImage G T p ↔ ∀ v : PrimeToFinitePlace p,
      tateEval G T p v z ∈ PrimeAdic.integralImage G T (placePrime p v) := by
  simp only [awayIntegralImage, AddSubgroup.mem_iInf, AddSubgroup.mem_comap,
    LinearMap.toAddMonoidHom_coe, Submodule.mem_toAddSubgroup]

/-- Integrality read off from `ℓ`-adic coordinates, as a preimage criterion. Let a map `e` to
the rational away Tate module have `ℓ`-adic coordinates `tateEval v (e x) = frame v
(padicEvalTensor v x)`, where at every retained place the preimage under `frame v` of the
integral `ℓ`-adic Tate image is the `ℤ_ℓ`-span of `L`. Then `e x` lies in the integral away
image if and only if `x` lies in the integral away source of `L`. No surjectivity of `e` is
assumed or concluded. -/
theorem mem_awayIntegralImage_iff_of_tateEval {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : Submodule ℤ V) (e : PrimeToFiniteAdeles p ⊗[ℚ] V → RationalAway G T p)
    (frame : ∀ v : PrimeToFinitePlace p,
      ℚ_[(placePrime p v : ℕ)] ⊗[ℚ] V → PrimeAdic.Rational G T (placePrime p v))
    (heval : ∀ v x, tateEval G T p v (e x) = frame v (padicEvalTensor p v x))
    (hframe : ∀ v y, frame v y ∈ PrimeAdic.integralImage G T (placePrime p v) ↔
      y ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] V 1) L)
    (x : PrimeToFiniteAdeles p ⊗[ℚ] V) :
    e x ∈ awayIntegralImage G T p ↔ x ∈ awayIntegralSource p L := by
  rw [mem_awayIntegralImage, mem_awayIntegralSource]
  exact forall_congr' fun v => by rw [heval, hframe]

end Langlands.GroupScheme.Tate.AwayPlace

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀))
    (p : ℕ)

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "V" => R ⊗[ℚ] A

namespace TameOrbit

variable {D p}

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
/-- Two representatives give the same orbit exactly when one is the right translate of the
other by an element of the level. -/
theorem mk_eq_mk_iff {M : Type} (U : TameLevel D p) (e e' : V → M) :
    TameOrbit.mk U e = TameOrbit.mk U e' ↔
      ∃ g ∈ U.subgroup, e' = fun x => e (x * (g.unop.val.1 : V)) := by
  let := precomposition (D := D) (p := p) M
  exact RightOrbit.mk_eq_mk U.subgroup e e'

end TameOrbit

section Level

variable {D C p}
variable [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    (X : HarrisKottwitzPrimeLocalTuple Dat P s)
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

variable {X hAway compatibility}

/-- Precompose an away frame with the right multiplication by a tame point. -/
def AwayFrame.precomp {a : HarrisGeometricPoint S} (f : X.AwayFrame hAway compatibility a)
    (g : TameGroup D p) : X.AwayFrame hAway compatibility a := by
  let := scalarExtensionAlgebraModule A A R
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk a.hom) hAway X.rationalAction
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk a.hom).left, ⊤) hAway
  exact FormIso.precomp f (ScalarExtensionSimilitudePoints.toSimilitudes
    (D.harrisPrimeToScalarExtensionContinuousEquiv (D.harrisHodgePELUnit C)
      (D.harrisHodgePELUnit_skew C) p g))

@[simp] theorem AwayFrame.precomp_apply {a : HarrisGeometricPoint S}
    (f : X.AwayFrame hAway compatibility a) (g : TameGroup D p) (x : V) :
    (AwayFrame.precomp f g).1 x = f.1 (x * (g.unop.val.1 : V)) := rfl

/-- **Away frames with the same integral image.** Let `U` be a tame level whose elements are
exactly the tame points whose right multiplication preserves an additive subgroup `Λ` of the
source and is congruent to the identity on `Λ` modulo `k`. Let two away frames at a geometric
point carry `Λ` exactly onto the same additive subgroup `T` of the away Tate module. Then they
are congruent modulo `k` on `Λ` exactly when one is obtained from the other by precomposition
with a point of `U`. -/
theorem awayFrames_congr_iff (U : TameLevel D p) (Λ : AddSubgroup V) (k : ℕ)
    (hU : ∀ g : TameGroup D p, g ∈ U.subgroup ↔
      (∀ x, x * (g.unop.val.1 : V) ∈ Λ ↔ x ∈ Λ) ∧
        ∀ x ∈ Λ, ∃ y ∈ Λ, x * (g.unop.val.1 : V) - x = k • y)
    {a : HarrisGeometricPoint S} (T : AddSubgroup (X.AwayTate a))
    (f f' : X.AwayFrame hAway compatibility a)
    (hf : ∀ x, f.1 x ∈ T ↔ x ∈ Λ) (hf' : ∀ x, f'.1 x ∈ T ↔ x ∈ Λ) :
    (∀ x ∈ Λ, ∃ t ∈ T, f'.1 x - f.1 x = k • t) ↔
      ∃ g ∈ U.subgroup, f' = AwayFrame.precomp f g := by
  let := scalarExtensionAlgebraModule A A R
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk a.hom) hAway X.rationalAction
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk a.hom).left, ⊤) hAway
  constructor
  · intro hcong
    obtain ⟨s, hs⟩ := FormIso.exists_precomp_eq f f'
    obtain ⟨g, hg⟩ := (D.harrisPrimeToScalarExtensionContinuousEquiv (D.harrisHodgePELUnit C)
      (D.harrisHodgePELUnit_skew C) p).surjective s
    have he : AwayFrame.precomp f g = f' := by
      change FormIso.precomp f (ScalarExtensionSimilitudePoints.toSimilitudes _) = f'
      rw [hg]
      exact hs
    have hfx : ∀ x, f'.1 x = f.1 (x * (g.unop.val.1 : V)) := fun x => by
      rw [← he]
      rfl
    refine ⟨g, (hU g).2 ⟨fun x => ?_, fun x hx => ?_⟩, he.symm⟩
    · rw [← hf, ← hfx, hf']
    · obtain ⟨t, ht, hxt⟩ := hcong x hx
      refine ⟨f.1.symm t, (hf _).1 (by rwa [LinearEquiv.apply_symm_apply]), f.1.injective ?_⟩
      rw [map_sub, ← hfx, hxt, map_nsmul, LinearEquiv.apply_symm_apply]
  · rintro ⟨g, hg, rfl⟩ x hx
    obtain ⟨-, hcong⟩ := (hU g).1 hg
    obtain ⟨y, hy, hxy⟩ := hcong x hx
    refine ⟨f.1 y, (hf y).2 hy, ?_⟩
    rw [AwayFrame.precomp_apply, ← map_sub, hxy, map_nsmul]

variable (X hAway compatibility) [IsLocallyNoetherian S]

/-- **The away level of a family of frames.** Let `U` be the tame level of the points whose
right multiplication preserves `Λ` and is congruent to the identity on `Λ` modulo `k`. Choose
at every geometric point an away frame carrying `Λ` exactly onto a subgroup `T a` of the away
Tate module, where transport along finite étale paths carries `T a` exactly onto `T a'`, and
where the transported frame at `a` is congruent modulo `k` on `Λ` to the chosen frame at
`a'`. Then the `U`-orbits of the chosen frames form an away level structure. -/
def awayLevelOfFrames (U : TameLevel D p) (Λ : AddSubgroup V) (k : ℕ)
    (hU : ∀ g : TameGroup D p, g ∈ U.subgroup ↔
      (∀ x, x * (g.unop.val.1 : V) ∈ Λ ↔ x ∈ Λ) ∧
        ∀ x ∈ Λ, ∃ y ∈ Λ, x * (g.unop.val.1 : V) - x = k • y)
    (T : ∀ a : HarrisGeometricPoint S, AddSubgroup (X.AwayTate a))
    (frame : ∀ a, X.AwayFrame hAway compatibility a)
    (hframe : ∀ a x, (frame a).1 x ∈ T a ↔ x ∈ Λ)
    (hpath : ∀ {a a' : HarrisGeometricPoint S}
      (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers) z,
      X.awayPath c z ∈ T a' ↔ z ∈ T a)
    (hcong : ∀ {a a' : HarrisGeometricPoint S}
      (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers),
      ∀ x ∈ Λ, ∃ t ∈ T a', X.awayPath c ((frame a).1 x) - (frame a').1 x = k • t) :
    X.AwayLevel hAway compatibility U where
  orbit a := TameOrbit.mk U (fun x => (frame a).1 x)
  represented a := ⟨frame a, rfl⟩
  transport {a a'} c := by
    obtain ⟨g, hg, he⟩ := (awayFrames_congr_iff U Λ k hU (T a') (frame a')
      (AwayFrame.pathEquiv c (frame a)) (hframe a') (fun x => by
        rw [AwayFrame.pathEquiv_apply, hpath, hframe])).1 (fun x hx => by
          obtain ⟨t, ht, hxt⟩ := hcong c x hx
          exact ⟨t, ht, by rw [AwayFrame.pathEquiv_apply]; exact hxt⟩)
    rw [TameOrbit.postcomp_mk, eq_comm, TameOrbit.mk_eq_mk_iff]
    refine ⟨g, hg, funext fun x => ?_⟩
    change X.awayPath c ((frame a).1 x) = (frame a').1 (x * (g.unop.val.1 : V))
    rw [← AwayFrame.pathEquiv_apply, he, AwayFrame.precomp_apply]

@[simp] theorem awayLevelOfFrames_orbit (U : TameLevel D p) (Λ : AddSubgroup V) (k : ℕ)
    (hU : ∀ g : TameGroup D p, g ∈ U.subgroup ↔
      (∀ x, x * (g.unop.val.1 : V) ∈ Λ ↔ x ∈ Λ) ∧
        ∀ x ∈ Λ, ∃ y ∈ Λ, x * (g.unop.val.1 : V) - x = k • y)
    (T : ∀ a : HarrisGeometricPoint S, AddSubgroup (X.AwayTate a))
    (frame : ∀ a, X.AwayFrame hAway compatibility a)
    (hframe : ∀ a x, (frame a).1 x ∈ T a ↔ x ∈ Λ)
    (hpath : ∀ {a a' : HarrisGeometricPoint S}
      (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers) z,
      X.awayPath c z ∈ T a' ↔ z ∈ T a)
    (hcong : ∀ {a a' : HarrisGeometricPoint S}
      (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers),
      ∀ x ∈ Λ, ∃ t ∈ T a', X.awayPath c ((frame a).1 x) - (frame a').1 x = k • t)
    (a : HarrisGeometricPoint S) :
    (X.awayLevelOfFrames hAway compatibility U Λ k hU T frame hframe hpath hcong).orbit a =
      TameOrbit.mk U (fun x => (frame a).1 x) := rfl

/-- An away level structure built from frames with a prescribed integral image does not depend
on the choice of the frames: any other frame at a geometric point that carries `Λ` exactly onto
`T a` and is congruent modulo `k` on `Λ` to the chosen one has the same orbit. -/
theorem awayLevelOfFrames_orbit_eq (U : TameLevel D p) (Λ : AddSubgroup V) (k : ℕ)
    (hU : ∀ g : TameGroup D p, g ∈ U.subgroup ↔
      (∀ x, x * (g.unop.val.1 : V) ∈ Λ ↔ x ∈ Λ) ∧
        ∀ x ∈ Λ, ∃ y ∈ Λ, x * (g.unop.val.1 : V) - x = k • y)
    (T : ∀ a : HarrisGeometricPoint S, AddSubgroup (X.AwayTate a))
    (frame : ∀ a, X.AwayFrame hAway compatibility a)
    (hframe : ∀ a x, (frame a).1 x ∈ T a ↔ x ∈ Λ)
    (hpath : ∀ {a a' : HarrisGeometricPoint S}
      (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers) z,
      X.awayPath c z ∈ T a' ↔ z ∈ T a)
    (hcong : ∀ {a a' : HarrisGeometricPoint S}
      (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers),
      ∀ x ∈ Λ, ∃ t ∈ T a', X.awayPath c ((frame a).1 x) - (frame a').1 x = k • t)
    (a : HarrisGeometricPoint S) (e : X.AwayFrame hAway compatibility a)
    (hmem : ∀ x, e.1 x ∈ T a ↔ x ∈ Λ)
    (hecong : ∀ x ∈ Λ, ∃ t ∈ T a, e.1 x - (frame a).1 x = k • t) :
    (X.awayLevelOfFrames hAway compatibility U Λ k hU T frame hframe hpath hcong).orbit a =
      TameOrbit.mk U (fun x => e.1 x) := by
  obtain ⟨g, hg, rfl⟩ :=
    (awayFrames_congr_iff U Λ k hU (T a) (frame a) e (hframe a) hmem).1 hecong
  rw [awayLevelOfFrames_orbit, TameOrbit.mk_eq_mk_iff]
  exact ⟨g, hg, rfl⟩

end Level

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

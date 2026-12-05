import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints
import Langlands.Shimura.Unitary.UnitaryLocalPoints
import Langlands.Shimura.Unitary.HarrisCMTypePlaces
import Langlands.Shimura.Unitary.KottwitzPrincipalSeries
import Langlands.Global.AdelicL2CommonLevel
import Langlands.Global.AdelicGroupProductNaturality

/-! # Local unitary occurrence from a finite adelic restriction

The inclusion of the finite adelic unitary group places a point supported at a prime in the
corresponding local factor of the similitude group. A nonzero intertwining map on the finite
adelic tensor product then gives a nonzero map from the local factor by fixing a vector in the
away factor. See `HarrisClozelSimilitudeLocalOccurrence.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open Langlands.Shimura.KottwitzUnramified (scalarExtension scalarExtensionEquiv)

/-- A nonzero intertwining map out of the scalar extension of a tensor product gives a nonzero
map from the first factor along a homomorphism acting trivially through the second factor. -/
theorem nonzero_localIntertwiningMap_of_tprod
    {k Ω G H Gp Ga V Vp Va T : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [Group G] [Group H] [Group Gp] [Group Ga]
    [AddCommGroup V] [Module k V] [AddCommGroup Vp] [Module k Vp]
    [AddCommGroup Va] [Module k Va] [AddCommGroup T] [Module Ω T]
    (π : Representation k G V) (πp : Representation k Gp Vp)
    (πa : Representation k Ga Va) (τ : Representation Ω H T)
    (φp : G →* Gp) (φa : G →* Ga) (i : H →* G)
    (ha : ∀ h, φa (i h) = 1)
    (e : π.Equiv (Representation.tprod (πp.comp φp) (πa.comp φa)))
    (R : Representation.IntertwiningMap ((scalarExtension Ω π).comp i) τ) (hR : R ≠ 0) :
    ∃ f : Representation.IntertwiningMap ((scalarExtension Ω πp).comp (φp.comp i)) τ,
      f ≠ 0 := by
  let σ := Representation.tprod (πp.comp φp) (πa.comp φa)
  let E : (scalarExtension Ω σ).Equiv (scalarExtension Ω π) :=
    (scalarExtensionEquiv Ω e).symm
  let S : Ω ⊗[k] (Vp ⊗[k] Va) →ₗ[Ω] T :=
    R.toLinearMap ∘ₗ E.toIntertwiningMap.toLinearMap
  let r (w : Va) : Vp →ₗ[k] Vp ⊗[k] Va := (TensorProduct.mk k Vp Va).flip w
  have hS (h : H) (t : Ω ⊗[k] (Vp ⊗[k] Va)) :
      S (scalarExtension Ω σ (i h) t) = τ h (S t) := by
    change R (E.toIntertwiningMap (scalarExtension Ω σ (i h) t)) =
      τ h (R (E.toIntertwiningMap t))
    rw [E.toIntertwiningMap.isIntertwining _ _]
    exact R.isIntertwining _ _ h (E t)
  have hr (h : H) (w : Va) : σ (i h) ∘ₗ r w = r w ∘ₗ πp (φp (i h)) := by
    ext v
    simp [σ, r, Representation.tprod_apply, ha]
  let f (w : Va) :
      Representation.IntertwiningMap ((scalarExtension Ω πp).comp (φp.comp i)) τ :=
    ⟨S ∘ₗ (r w).baseChange Ω, fun h => by
      apply LinearMap.ext
      intro t
      change S ((r w).baseChange Ω (scalarExtension Ω πp (φp (i h)) t)) =
        τ h (S ((r w).baseChange Ω t))
      rw [← hS]
      change S (((r w).baseChange Ω ∘ₗ (πp (φp (i h))).baseChange Ω) t) =
        S (((σ (i h)).baseChange Ω ∘ₗ (r w).baseChange Ω) t)
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hr]⟩
  by_contra! h
  have hzero : S = 0 := by
    let : Module k T := Module.compHom T (algebraMap k Ω)
    let : IsScalarTower k Ω T := IsScalarTower.of_compHom k Ω T
    apply TensorProduct.AlgebraTensorModule.ext
    intro a t
    refine TensorProduct.inductionOn t (fun v w => ?_) (fun x y hx hy => ?_)
    · exact DFunLike.congr_fun (h (f w)) (a ⊗ₜ[k] v)
    · simp only [TensorProduct.tmul_add, map_add, hx, hy]
  apply hR
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  obtain ⟨t, rfl⟩ := E.surjective v
  exact DFunLike.congr_fun hzero t

/-- Fixing one vector in the first factor of a tensor product with trivial first-factor action
preserves equivariance, and some such vector preserves nonvanishing. -/
theorem nonzero_finiteIntertwiningMap_of_tprod
    {Ω H X Y T : Type*} [Field Ω] [Group H]
    [AddCommGroup X] [Module Ω X] [AddCommGroup Y] [Module Ω Y]
    [AddCommGroup T] [Module Ω T]
    (σ : Representation Ω H Y) (τ : Representation Ω H T)
    (R : (Representation.tprod (1 : Representation Ω H X) σ).IntertwiningMap τ) (hR : R ≠ 0) :
    ∃ f : σ.IntertwiningMap τ, f ≠ 0 := by
  let f (x : X) : σ.IntertwiningMap τ :=
    ⟨R.toLinearMap ∘ₗ TensorProduct.mk Ω X Y x, fun h => by
      ext y
      simpa [Representation.tprod_apply] using R.isIntertwining _ _ h (x ⊗ₜ[Ω] y)⟩
  by_contra! h
  apply hR
  apply Representation.IntertwiningMap.ext
  apply TensorProduct.ext'
  intro x y
  exact DFunLike.congr_fun (h (f x)) y

section FiniteAdelic

open NumberField _root_.Algebra _root_.CategoryTheory Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open AdelicGroupPoints
open Langlands.Shimura.KottwitzUnramified (LocalPoints)

set_option quotPrecheck false

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1)) [Module.Finite ℚ A]

local notation "U" => D.rationalUnitaryGroupScheme
local notation "G" => D.rationalGroupScheme
local notation "ι" => D.rationalUnitaryInclusion
local notation "σ" => D.rationalInvolution
local notation "Uf" => FiniteAdelicGroupPoints ℚ U
local notation "unitaryMap" => AdelicGroupPoints.map ℚ U G ι

/-- Inclusion of the finite adelic unitary group into the finite adelic similitude group. -/
def unitaryFiniteAdelicInclusion : Uf →* (σ).FiniteAdelicPoints :=
  D.finiteAdelicPointsContinuousEquiv.toMulEquiv.toMonoidHom.comp
    ((U).affinePointsTarget ι (CommAlgCat.of ℚ (FiniteAdeles ℚ)))

omit [Module.Finite ℚ A] in
/-- On points with trivial archimedean component, the adelic inclusion has trivial real
component and finite component given by `unitaryFiniteAdelicInclusion`. -/
theorem adelicPointsContinuousEquiv_unitary_ofFinite (u : Uf) :
    D.adelicPointsContinuousEquiv (unitaryMap (ofFinite ℚ U u)) =
      (1, unitaryFiniteAdelicInclusion D u) := by
  rw [ofFinite_eq_pair, Langlands.Automorphic.GroupSchemeFunctions.map_pair, map_one,
    ← ofFinite_eq_pair, D.adelicPointsContinuousEquiv_ofFinite]
  rfl

local notation "finAt" => fun p =>
  (finite ℚ U).toMonoidHom.comp (ofPlace ℚ U (.inr p))

private theorem finiteLocalMap_unitaryFiniteAdelicInclusion (p q : Global.FinitePlace ℚ)
    (u : PlaceGroupPoints ℚ U (.inr p)) :
    (σ).finiteLocalMap q (unitaryFiniteAdelicInclusion D (finAt p u)) =
      D.unitaryLocalInclusion q (atPlace ℚ U (.inr q) (ofPlace ℚ U (.inr p) u)) := by
  let z := unitaryMap (ofPlace ℚ U (.inr p) u)
  have hz : finite ℚ G z = (U).affinePointsTarget ι _ (finAt p u) :=
    finite_map ℚ U ι _
  change (σ).pointsMap (AlgebraInvolution.finiteEvaluation q)
      (D.finiteAdelicPointsEquiv ((U).affinePointsTarget ι _ (finAt p u))) = _
  rw [← hz, ← D.finiteAdelicPointsEquiv_evaluation]
  refine (congrArg (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ (FiniteCompletion ℚ q)))
    (atFinitePlace_eq_finite ℚ G q z)).symm.trans ?_
  change D.rationalAffinePointsEquiv _ (atPlace ℚ G (.inr q) z) = _
  rw [atPlace_map, D.unitaryLocalInclusion_apply, affinePointsTarget_apply]
  rfl

private theorem away_unitaryFiniteAdelicInclusion (p : ℕ) [Fact p.Prime]
    (u : PlaceGroupPoints ℚ U (.inr (rationalPrimePlace p))) :
    ((σ).finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero
      (unitaryFiniteAdelicInclusion D (finAt (rationalPrimePlace p) u))).2 = 1 := by
  let z := unitaryMap (ofPlace ℚ U (.inr (rationalPrimePlace p)) u)
  have hz : finite ℚ G z = (U).affinePointsTarget ι _ (finAt (rationalPrimePlace p) u) :=
    finite_map ℚ U ι _
  have hloc (q : PrimeToFinitePlace p) : atPlace ℚ G (.inr q.val) z = 1 := by
    have hne : (Sum.inr q.val : Place ℚ) ≠ .inr (rationalPrimePlace p) := fun h =>
      q.property (Sum.inr_injective h ▸ natCast_mem_rationalPrimePlace p)
    rw [atPlace_map, atPlace_ofPlace_of_ne ℚ U _ _ hne, map_one]
  let a := CommAlgCat.ofHom (primeToFiniteRestriction p).toAlgHom
  rw [(σ).finiteAdelicPointsSplit_apply_snd]
  change (σ).pointsMap a.hom
    (D.rationalAffinePointsEquiv _ ((U).affinePointsTarget ι _ (finAt (rationalPrimePlace p) u))) = 1
  rw [← hz]
  refine (D.rationalAffinePointsEquiv_naturality a (finite ℚ G z)).symm.trans ?_
  let e := D.rationalAffinePointsEquiv (CommAlgCat.of ℚ (PrimeToFiniteAdeles p))
  refine (congrArg e ?_).trans (map_one e)
  change (G).affinePointMap a (finite ℚ G z) = 1
  rw [← map_one ((G).affinePointMap a)]
  apply (G).affinePointEvaluation_injective
  funext f
  change (G).affinePointEvaluation _ ((G).affinePointMap a (finite ℚ G z)) f =
    (G).affinePointEvaluation _ ((G).affinePointMap a 1) f
  rw [(G).affinePointEvaluation_map, (G).affinePointEvaluation_map]
  apply Subtype.ext
  funext q
  change ((G).affinePointEvaluation _ (finite ℚ G z) f) q.val =
    ((G).affinePointEvaluation (CommAlgCat.of ℚ (FiniteAdeles ℚ)) 1 f) q.val
  rw [← evaluation_atPlace_ofFinite, ← evaluation_atPlace_ofFinite]
  change (G).affinePointEvaluation _ (atFinitePlace ℚ G q.val (ofFinite ℚ G (finite ℚ G z))) f =
    (G).affinePointEvaluation _ (atFinitePlace ℚ G q.val (ofFinite ℚ G 1)) f
  rw [atFinitePlace_eq_finite, finite_ofFinite, ← atFinitePlace_eq_finite,
    map_one, map_one]
  exact congrArg (fun x => (G).affinePointEvaluation _ x f) (hloc q)

/-- A nonzero finite-adelic equivariant map into an adelic unitary representation gives a
nonzero map from the local factor at each prime, for any given tensor factorization. -/
theorem nonzero_unitaryLocalIntertwiningMap_of_finite
    {K V T : Type} [Field K] [Algebra K ℂ] [AddCommGroup V] [Module K V]
    [AddCommGroup T] [Module ℂ T]
    (πf : Representation K (σ).FiniteAdelicPoints V)
    (τ : Representation ℂ (AdelicGroupPoints ℚ U) T)
    (R : Representation.IntertwiningMap ((scalarExtension ℂ πf).comp
        (unitaryFiniteAdelicInclusion D)) (τ.comp (ofFinite ℚ U).toMonoidHom)) (hR : R ≠ 0)
    (p : ℕ) [Fact p.Prime]
    (πp : SmoothRep.{0, 0, 0} K (LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)))
    (πaway : Rep.{0} K ((σ).PrimeToPoints p))
    (e : πf.Equiv (Representation.tprod
      (πp.representation.comp ((σ).finiteLocalMap (rationalPrimePlace p)).toMonoidHom)
      (πaway.ρ.comp ((MonoidHom.snd _ _).comp
        ((σ).finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom)))) :
    ∃ f : Representation.IntertwiningMap
        ((scalarExtension ℂ πp.representation).comp (D.unitaryLocalInclusion (rationalPrimePlace p)))
        (τ.comp (ofPlace ℚ U (.inr (rationalPrimePlace p)))), f ≠ 0 := by
  let j := finAt (rationalPrimePlace p)
  have hj (u : PlaceGroupPoints ℚ U (.inr (rationalPrimePlace p))) :
      ofFinite ℚ U (j u) = ofPlace ℚ U (.inr (rationalPrimePlace p)) u := by
    apply ofFinite_finite_of_atPlace_inl
    intro w
    exact atPlace_ofPlace_of_ne ℚ U _ _ Sum.inl_ne_inr u
  let R' : Representation.IntertwiningMap
      ((scalarExtension ℂ πf).comp ((unitaryFiniteAdelicInclusion D).comp j))
      (τ.comp (ofPlace ℚ U (.inr (rationalPrimePlace p)))) :=
    ⟨R.toLinearMap, fun g => by
      apply LinearMap.ext
      intro v
      have h := R.isIntertwining _ _ (j g) v
      change R (scalarExtension ℂ πf (unitaryFiniteAdelicInclusion D (j g)) v) =
        τ (ofFinite ℚ U (j g)) (R v) at h
      rw [hj] at h
      exact h⟩
  have hR' : R' ≠ 0 := fun h => hR (Representation.IntertwiningMap.ext
    (LinearMap.ext fun v => DFunLike.congr_fun h v))
  have hφ : ((σ).finiteLocalMap (rationalPrimePlace p)).toMonoidHom.comp
      ((unitaryFiniteAdelicInclusion D).comp j) = D.unitaryLocalInclusion (rationalPrimePlace p) :=
    MonoidHom.ext fun u => (finiteLocalMap_unitaryFiniteAdelicInclusion D _ _ u).trans
      (congrArg (D.unitaryLocalInclusion _) (atPlace_ofPlace_same ℚ U _ u))
  rw [← hφ]
  exact nonzero_localIntertwiningMap_of_tprod πf πp.representation πaway.ρ _
    ((σ).finiteLocalMap (rationalPrimePlace p)).toMonoidHom
    ((MonoidHom.snd _ _).comp
      ((σ).finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom)
    ((unitaryFiniteAdelicInclusion D).comp j)
    (away_unitaryFiniteAdelicInclusion D p) e R' hR'

end FiniteAdelic

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

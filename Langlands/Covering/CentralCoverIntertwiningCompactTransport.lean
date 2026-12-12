import Langlands.Covering.CentralCoverEisensteinCompactCutoffs
import Langlands.Covering.CentralCoverEisensteinCompactComparison
import Langlands.Covering.CentralCoverIntertwiningSmoothSlices
import Langlands.Analysis.Meromorphic.RootFactorization
import Langlands.Global.AdelicEisensteinFiniteCompactChangeProof
import Langlands.Global.AdelicInducedRightTranslate

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Analysis.Meromorphic Langlands.Automorphic.GroupSchemeFunctions

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left] {l' : M' ⟶ Q}
  (proj : Q ⟶ M') (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
  (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E)
  {K L : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hQ : IsIwasawaCompact q K)
  (hL : IsIwasawaCompact p L) (hLQ : IsIwasawaCompact q L)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- For two maximal compacts with the same archimedean image, a normalized
covering intertwiner is a finite sum of intertwiners computed using the
second compact, with entire scalar factors and fixed pointwise cutoffs. -/
def CoverIntertwiningCompactTransportStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  have := ‹IsAffineHom G.X.hom›
  have := ‹IsTopologicalGroup E›
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
  IsParabolicSubgroup q → LeviSubgroup.IsGeometricUnipotentRadical iV →
  IsIso (subgroupMultiplication l' iV) → IsWeylConjugation p l q l' w c →
  IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU → IsUnipotentLift π σ _ jV →
  IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F G L →
  K.map (infinite F G).toMonoidHom = L.map (infinite F G).toMonoidHom → 0 < N → IsClosedSubgroup rho →
  ∀ φ : E → ℂ, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ →
    ∃ (m : ℕ) (cut : Fin m → E → ℂ) (b : Fin m → ComplexCharacterParameter F P → ℂ)
      (h : Fin m → E → ℂ),
      (∀ j, IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
        (L.comap (ofInfinite F G).toMonoidHom) rho (cut j)) ∧
      (∀ j, IsEntireInCoordinates (b j)) ∧
      ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ g,
        intertwiningOperator hK hQ π σ iU l iV jV c proj w φ lam g =
          ∑ j, b j lam * h j g * intertwiningOperator hL hLQ π σ iU l iV jV c proj w (cut j) lam g

set_option maxHeartbeats 6000000 in
theorem coverIntertwiningCompactTransport :
    CoverIntertwiningCompactTransportStatement.{u, v} r hA hT (l' := l') proj w c π σ jU jV hK hQ hL hLQ
      rho hsmooth hcalc := by
  intro hG hU hq hV hmul hw hπ hσ hjU hjV hKmax hLmax hinf hN hrho φ hφ
  classical
  obtain ⟨S, cut, hcut, htw⟩ := coverEisensteinFiniteCompactCutoffs F G P M U p iU l K L hK hL
    hKmax hLmax hinf E π σ jU hπ hσ hjU rho hsmooth hcalc φ hφ
  choose R hR using fun x : S => coverIntertwiningSmoothSlices F G P M U Q M' V A p iU l a r hA hT q
    iV l' proj w c hG hU hq hV hmul hw E π σ jU jV hπ hσ hjU hjV L hL hLQ rho hN hrho hsmooth hcalc
    (cut x.val) hLmax (hcut x.val x.property)
  let bound := ∑ x : S, max (R x) 0
  have hBound (x : S) : R x ≤ bound := (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun y => max (R y) 0) (fun y _ => le_max_right (R y) 0) (Finset.mem_univ x))
  have hopen := IsMaximalCompactSubgroup.isOpen_intersection_of_infinite_eq F G L K hKmax hinf.symm
  let Δ := fun g => hLQ.height g - hQ.height g
  have hFinite : (range Δ).Finite := hLQ.finite_range_height_sub hQ hopen
  let T := hFinite.toFinset
  let wp := weylParameter l c proj
  let I := S ×ˢ T
  let e : I ≃ Fin I.card := I.equivFin
  let wt (x : RealCharacterDual F P × RealCharacterDual F Q) : ComplexCharacterParameter F P →ₗ[ℂ] ℂ :=
    (complexParameterPairing F P).flip x.1 + ((complexParameterPairing F Q).flip x.2).comp wp
  let b (i : Fin I.card) (lam) := Complex.exp (wt (e.symm i).val lam)
  let ind (i : Fin I.card) (g : E) : ℂ := if Δ (π g) = (e.symm i).val.2 then 1 else 0
  refine ⟨I.card, fun i => cut (e.symm i).val.1, b, ind,
    fun i => hcut _ (Finset.mem_product.mp (e.symm i).property).1,
    fun i _ e' => ((wt (e.symm i).val).comp e'.toLinearMap).toContinuousLinearMap.differentiable.cexp,
    bound, fun lam hlam g => ?_⟩
  let eV := coverRepresentedRadicalLift iV jV
  let rawL (f : E → ℂ) := intertwiningIntegral hL π σ iU (iV ≫ q) eV w f lam g
  let opL (f : E → ℂ) := intertwiningOperator hL hLQ π σ iU l iV jV c proj w f lam g
  have hraw : intertwiningIntegral hK π σ iU (iV ≫ q) eV w φ lam g =
      ∑ v ∈ S, Complex.exp (complexParameterPairing F P lam v) * rawL (cut v) :=
    coverIntertwiningIntegral_eq_finset_sum_of_twist S _ φ cut lam hK hL (htw lam) iU (iV ≫ q) eV w g
      (fun x hx => (hR ⟨x, hx⟩ lam (fun α hα => (hBound ⟨x, hx⟩).trans_lt (hlam α hα))).1 g)
  have hUntwist (f : E → ℂ) : rawL f = hLQ.heightPower (wp lam) (π g) * opL f := by
    symm
    change hLQ.heightPower (wp lam) (π g) * (hLQ.heightPower (-(wp lam)) (π g) * rawL f) = _
    rw [← mul_assoc, mul_comm (hLQ.heightPower (wp lam) (π g)), hLQ.heightPower_neg_mul, one_mul]
  have hRatio :
      hQ.heightPower (-(wp lam)) (π g) * hLQ.heightPower (wp lam) (π g) =
        ∑ t ∈ T, (if Δ (π g) = t then 1 else 0) * Complex.exp (complexParameterPairing F Q (wp lam) t) := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq T (Δ (π g)), ite_eq_left (hFinite.mem_toFinset.mpr ⟨π g, rfl⟩)]
    simp only [IsIwasawaCompact.heightPower, ← Complex.exp_add, Δ, map_sub, map_neg, LinearMap.neg_apply]
    congr 1
    ring
  have hSum :
      (∑ i, b i lam * ind i g * opL (cut (e.symm i).val.1)) =
        ∑ x ∈ I, Complex.exp (wt x lam) * (if Δ (π g) = x.2 then 1 else 0) * opL (cut x.1) := by
    rw [← Finset.sum_coe_sort I]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  rw [hSum, Finset.sum_product]
  change hQ.heightPower (-(wp lam)) (π g) *
    intertwiningIntegral hK π σ iU (iV ≫ q) eV w φ lam g = _
  rw [hraw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hUntwist]
  calc
    _ = Complex.exp (complexParameterPairing F P lam v) *
        (hQ.heightPower (-(wp lam)) (π g) * hLQ.heightPower (wp lam) (π g)) * opL (cut v) := by ring
    _ = _ := by
      rw [hRatio, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [wt, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply, Complex.exp_add]
      ring

end Langlands.Covering.CentralCover

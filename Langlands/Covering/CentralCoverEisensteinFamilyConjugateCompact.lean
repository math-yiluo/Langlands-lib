import Langlands.Covering.CentralCoverEisensteinFamilyRegularComparison
import Langlands.Covering.CentralCoverSmoothRightTranslation
import Langlands.Covering.CentralCoverFixedProfileConstantTerm
import Langlands.Global.AdelicEisensteinFamilyCompactConjugation
import Langlands.Global.AdelicEisensteinConjugateCompactProof
import Langlands.Global.AdelicInducedRightTranslate

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme.RealTorusSpace
open Langlands.Global.RepresentationGrowth

universe u v w z

section RightTranslation

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {N d : ℕ} {rho : MatrixRepresentation G (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d G.X.hom} {hcalc : AdelicDifferentialCommutator F G hsmooth}

/-- Right translation preserves covering automorphy when it conjugates the
new archimedean compact preimage into the old one. -/
theorem IsCoverAutomorphicFunctionOn.rightTranslate_of_conj_le
    (hπ : IsFiniteCentralCovering π) (hG : IsConnectedReductive G) (hN : 0 < N)
    {Γ : Subgroup E} {K L : Subgroup (InfiniteAdelicGroupPoints F G)} {f : E → ℂ}
    (hf : IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ L rho f)
    (b : E) (hb : ∀ k ∈ infiniteSubgroupPreimage π K, b⁻¹ * k * b ∈ infiniteSubgroupPreimage π L) :
    IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ K rho (fun x => f (x * b)) := by
  let T := LinearMap.funLeft ℂ ℂ (fun x : E => x * b)
  let W := Submodule.span ℂ (Set.range fun k : infiniteSubgroupPreimage π L => fun x : E => f (x * k))
  let : FiniteDimensional ℂ W := hf.2.2.1
  let : FiniteDimensional ℂ (W.map T) := inferInstance
  refine ⟨fun g hg x => ?_, hf.2.1.rightTranslate hπ b, ?_,
    hf.2.2.2.1.rightTranslate hcalc hG hπ hf.2.1 b, ?_⟩
  · change f ((g * x) * b) = f (x * b)
    rw [mul_assoc, hf.1 g hg (x * b)]
  · apply Submodule.finiteDimensional_of_le (S₂ := W.map T)
    apply Submodule.span_le.mpr
    rintro q ⟨k, rfl⟩
    refine Submodule.mem_map.mpr ⟨fun x => f (x * (b⁻¹ * k * b)),
      Submodule.subset_span ⟨⟨b⁻¹ * k * b, hb k k.property⟩, rfl⟩, ?_⟩
    funext x
    change f (x * b * (b⁻¹ * (k : E) * b)) = f (x * k * b)
    congr 1
    group
  · obtain ⟨C, r, hC, hr, hBd⟩ := (coverModerateGrowth_iff_heightBound rho hN f).mp hf.2.2.2.2
    let H := adelicHeight F G rho
    have hH (x : E) : 0 < H (π x) := zero_lt_one.trans_le (one_le_adelicHeight F G rho hN _)
    refine (coverModerateGrowth_iff_heightBound rho hN _).mpr
      ⟨C * H (π b) ^ r, r, mul_pos hC (Real.rpow_pos_of_pos (hH b) _), hr, fun x => ?_⟩
    calc
      ‖f (x * b)‖ ≤ C * H (π (x * b)) ^ r := hBd _
      _ ≤ C * (H (π x) * H (π b)) ^ r := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hH _).le (by rw [map_mul]; exact adelicHeight_mul_le F G rho hN _ _) hr)
          hC.le
      _ = C * H (π b) ^ r * H (π x) ^ r := by
        rw [Real.mul_rpow (hH x).le (hH b).le]
        ring

end RightTranslation

section Heights

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} {E : Type v} [Group E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
  (b : E) (t : AdelicGroupPoints F G) (hb : π b = t)
  (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact p (K.map (MulAut.conj t⁻¹).toMonoidHom))

include hb in
private theorem coverParameterTwist_mul_conjInv (φ : E → ℂ) (lam : ComplexCharacterParameter F P) (g : E) :
    parameterTwist hK' π φ lam (g * b) = hK'.heightPower lam t *
      parameterTwist hK π (fun x => φ (x * b)) lam g := by
  simp only [parameterTwist, map_mul, hb, hK.heightPower_mul_conjInv t hK']
  ring

include hb in
/-- The covering Eisenstein series transforms under conjugation of the compact by the
height power at the projection of the right translating element. -/
theorem coverEisensteinSeries_mul_conjInv (φ : E → ℂ) (lam : ComplexCharacterParameter F P) (g : E) :
    eisensteinSeries hK' π σ φ lam (g * b) = hK'.heightPower lam t *
      eisensteinSeries hK π σ (fun x => φ (x * b)) lam g := by
  unfold eisensteinSeries
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  rw [← mul_assoc, coverParameterTwist_mul_conjInv π b t hb hK hK']

variable [LocallyOfFiniteType G.X.hom]
  {U V : GroupScheme (Spec (CommRingCat.of F))} [IsAffine V.X.left]
  (iU : U ⟶ P) (rad : V ⟶ G) [IsClosedImmersion rad.hom.hom.left]
  (jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range rad) →* E)
  (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)

include hb in
/-- The raw quotient integral obeys the same source height transformation as the series. -/
theorem coverIntertwiningIntegral_mul_conjInv (φ : E → ℂ) (lam : ComplexCharacterParameter F P) (g : E) :
    intertwiningIntegral hK' π σ iU rad jV n φ lam (g * b) = hK'.heightPower lam t *
      intertwiningIntegral hK π σ iU rad jV n (fun x => φ (x * b)) lam g := by
  unfold intertwiningIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold intertwiningIntegrand
  rw [← mul_assoc, coverParameterTwist_mul_conjInv π b t hb hK hK']

end Heights

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {a' : A'.toGrp ⟶ M'} (r' : ParabolicRootPresentation q l' a')
  [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
  [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
  (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp)
  (proj : Q ⟶ M') (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
  {K : Subgroup (AdelicGroupPoints F G)} (hKP : IsIwasawaCompact p K) (hKQ : IsIwasawaCompact q K)
  (s : InfiniteAdelicGroupPoints F G)
  (hKP' : IsIwasawaCompact p (K.map (MulAut.conj (ofInfinite F G s)⁻¹).toMonoidHom))
  (hKQ' : IsIwasawaCompact q (K.map (MulAut.conj (ofInfinite F G s)⁻¹).toMonoidHom))
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- The regular family comparison passes to an archimedean conjugate
of the Iwasawa compact using a lift of the conjugating element. -/
def CoverEisensteinFamilyConjugateCompactStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  have := ‹IsTopologicalGroup E›
  have := hN
  IsFiniteCentralCovering π → IsConnectedReductive G →
  CoverFamilyRegularComparison.{u, v, w, z} iU l r hA hT iV l' r' hA' hT' proj n c
    hKP hKQ π σ jU jV rho hsmooth hcalc →
  CoverFamilyRegularComparison.{u, v, w, z} iU l r hA hT iV l' r' hA' hT' proj n c
    hKP' hKQ' π σ jU jV rho hsmooth hcalc

set_option maxHeartbeats 8500000 in
theorem coverEisensteinFamilyConjugateCompact : CoverEisensteinFamilyConjugateCompactStatement.{u, v, w, z}
    r hA hT r' hA' hT' proj n c hKP hKQ s hKP' hKQ' (π := π) (σ := σ) jU jV rho hN hsmooth hcalc := by
  intro hπ hG hcmp Ix _ φ b Db hφ hb EP DP hEP hEPreg Jx _ ψ coeff Dc hψ hcoeff hMreg R
  classical
  let t := ofInfinite F G s
  obtain ⟨g₀, hg₀⟩ := hπ.surjective t
  let K' := K.map (MulAut.conj t⁻¹).toMonoidHom
  have hConj (k : E) (hk : k ∈ infiniteSubgroupPreimage π (K.comap (ofInfinite F G).toMonoidHom)) :
      g₀⁻¹ * k * g₀ ∈ infiniteSubgroupPreimage π (K'.comap (ofInfinite F G).toMonoidHom) := by
    obtain ⟨y, hy, hmap⟩ := hk
    have hImage : (ofInfinite F G).toMonoidHom (s⁻¹ * y * s) =
        t⁻¹ * (ofInfinite F G).toMonoidHom y * t := by
      simp only [t, ContinuousMonoidHom.coe_toMonoidHom, map_mul, map_inv]
      rfl
    refine ⟨s⁻¹ * y * s, ?_, ?_⟩
    · refine ⟨ofInfinite F G y, hy, ?_⟩
      change t⁻¹ * (ofInfinite F G).toMonoidHom y * (t⁻¹)⁻¹ = _
      rw [inv_inv, hImage]
    · rw [hImage, hmap, map_mul, map_mul, map_inv, hg₀]
  let φ' (i : Ix) (g : E) := φ i (g * g₀)
  let ψ' (i : Jx) (g : E) := ψ i (g * g₀)
  have hφ' (i : Ix) := (hφ i).rightTranslate_of_conj_le hπ hG hN g₀ hConj
  have hψ' (i : Jx) := (hψ i).rightTranslate_of_conj_le hπ hG hN g₀ hConj
  let wp := weylParameter l c proj
  let lP : ComplexCharacterParameter F P →ₗ[ℂ] ℂ := -complexParameterPairingAt (hKP'.height t)
  let lQ : ComplexCharacterParameter F P →ₗ[ℂ] ℂ := (complexParameterPairingAt (hKQ'.height t)).comp wp
  let EP' (lam : ComplexCharacterParameter F P) (g : E) := EP lam (g * g₀) * Complex.exp (lP lam)
  let coeff' (i : Jx) (lam : ComplexCharacterParameter F P) := coeff i lam * Complex.exp (lQ lam) * Complex.exp (lP lam)
  have hEP' (g : E) : IsMeromorphicInCoordinatesOn (fun lam => EP' lam g) DP := (hEP (g * g₀)).mul_exp lP
  have hcoeff' (i : Jx) : IsMeromorphicInCoordinatesOn (coeff' i) Dc := ((hcoeff i).mul_exp lQ).mul_exp lP
  have hPfactor (lam : ComplexCharacterParameter F P) : Complex.exp (lP lam) = hKP'.heightPower (-lam) t := by
    simp only [lP, LinearMap.neg_apply, IsIwasawaCompact.heightPower, complexParameterPairingAt,
      LinearMap.coe_mk, AddHom.coe_mk, map_neg]
  have hQfactor (lam : ComplexCharacterParameter F P) : Complex.exp (lQ lam) = hKQ'.heightPower (wp lam) t := rfl
  have hSeriesP := coverEisensteinSeries_mul_conjInv π σ g₀ t hg₀ hKP hKP'
  have hSeriesQ := coverEisensteinSeries_mul_conjInv π σ g₀ t hg₀ hKQ hKQ'
  have hOperator (f : E → ℂ) (lam : ComplexCharacterParameter F P) (g : E) :
      intertwiningOperator hKP' hKQ' π σ iU l iV jV c proj n f lam (g * g₀) =
        (hKQ'.heightPower (-wp lam) t * hKP'.heightPower lam t) *
          intertwiningOperator hKP hKQ π σ iU l iV jV c proj n (fun x => f (x * g₀)) lam g := by
    simp only [intertwiningOperator, map_mul, hg₀, hKQ.heightPower_mul_conjInv t hKQ',
      coverIntertwiningIntegral_mul_conjInv π σ g₀ t hg₀ hKP hKP']
    ring
  obtain ⟨Rp, hp⟩ := hEPreg
  have hEPreg' : ∃ T : ℝ, ∀ lam, r.IsRegularParameter hA hT T lam → ∀ g,
      EP' lam g = ∑ i, b i lam * eisensteinSeries hKP π σ (φ' i) lam g := by
    refine ⟨Rp, fun lam hlam g => ?_⟩
    change EP lam (g * g₀) * Complex.exp (lP lam) = _
    rw [hp lam hlam (g * g₀), Finset.sum_mul, hPfactor]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hSeriesP (φ i)]
    change b i lam * (_ * eisensteinSeries hKP π σ (φ' i) lam g) * _ = _
    linear_combination (b i lam * eisensteinSeries hKP π σ (φ' i) lam g) * hKP'.heightPower_neg_mul lam t
  obtain ⟨Rm, hm⟩ := hMreg
  have hMreg' : ∃ T : ℝ, ∀ lam, r.IsRegularParameter hA hT T lam → ∀ g,
      ∑ i, b i lam * intertwiningOperator hKP hKQ π σ iU l iV jV c proj n (φ' i) lam g =
        ∑ i, coeff' i lam * ψ' i g := by
    refine ⟨Rm, fun lam hlam g => ?_⟩
    have hnormalize : (hKQ'.heightPower (-wp lam) t * hKP'.heightPower lam t) *
        (Complex.exp (lQ lam) * Complex.exp (lP lam)) = 1 := by
      rw [hQfactor, hPfactor]
      calc
        _ = (hKQ'.heightPower (-wp lam) t * hKQ'.heightPower (wp lam) t) *
            (hKP'.heightPower (-lam) t * hKP'.heightPower lam t) := by ring
        _ = 1 := by rw [hKQ'.heightPower_neg_mul, hKP'.heightPower_neg_mul, mul_one]
    calc
      _ = (∑ i, b i lam * intertwiningOperator hKP' hKQ' π σ iU l iV jV c proj n (φ i) lam (g * g₀)) *
            (Complex.exp (lQ lam) * Complex.exp (lP lam)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hOperator (φ i)]
        change _ = _ * (_ * intertwiningOperator hKP hKQ π σ iU l iV jV c proj n (φ' i) lam g) * _
        linear_combination -(b i lam * intertwiningOperator hKP hKQ π σ iU l iV jV c proj n (φ' i) lam g) * hnormalize
      _ = _ := by
        rw [hm lam hlam (g * g₀), Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by simp only [coeff', ψ']; ring
  obtain ⟨m, e, O, hO, hne, hEq⟩ := hcmp φ' b Db hφ' hb EP' DP hEP' hEPreg' ψ' coeff' Dc hψ' hcoeff' hMreg' R
  refine ⟨m, e, O, hO, hne, fun x hx => ⟨(hEq x hx).1, fun g => ?_⟩⟩
  have heq := (hEq x hx).2 (g * g₀⁻¹)
  change EP (e x) (g * g₀⁻¹ * g₀) * Complex.exp (lP (e x)) = _ at heq
  rw [inv_mul_cancel_right] at heq
  have hback : EP (e x) g = hKP'.heightPower (e x) t * (EP (e x) g * Complex.exp (lP (e x))) := by
    rw [hPfactor]
    linear_combination -(EP (e x) g) * hKP'.heightPower_neg_mul (e x) t
  rw [hback, heq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have htarget := hSeriesQ (ψ i) (wp (e x)) (g * g₀⁻¹)
  rw [inv_mul_cancel_right] at htarget
  rw [htarget]
  simp only [coeff', hQfactor, hPfactor, ψ']
  linear_combination (coeff i (e x) * hKQ'.heightPower (wp (e x)) t *
    eisensteinSeries hKQ π σ (ψ' i) (wp (e x)) (g * g₀⁻¹)) * hKP'.heightPower_neg_mul (e x) t

end Langlands.Covering.CentralCover

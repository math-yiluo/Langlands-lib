import Langlands.Covering.CentralCoverEisensteinFamilyRegularComparison
import Langlands.Covering.CentralCoverIntertwiningConjugateTarget
import Langlands.Covering.CentralCoverParabolicSubgroupConjugation
import Langlands.Covering.CentralCoverTorusLeftTranslation
import Langlands.Global.AdelicEisensteinFamilyConjugateTarget
import Langlands.Global.AdelicInducedRightTranslate

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme.RealTorusSpace

universe u v w z

section ConjugateSeries

variable {F : Type u} [Field F] [NumberField F]
  {G Q M' V : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine Q.X.left]
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
  (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  [IsClosedImmersion (q ≫ (G.innerIso s).hom).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact q K)
  (hK' : IsIwasawaCompact (q ≫ (G.innerIso s).hom) K)
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jV : parabolicUnipotentImage F q iV →* E}
  {jV' : parabolicUnipotentImage F (q ≫ (G.innerIso s).hom) iV →* E}

/-- Conjugating the target parabolic and left translating its section by the
inverse rational lift changes the Eisenstein series by the target height factor. -/
theorem coverEisensteinSeries_conjugateParabolic (hσ : IsRationalLift π σ)
    (hjV : IsUnipotentLift π σ _ jV) (hjV' : IsUnipotentLift π σ _ jV')
    (hl' : IsRationalLeviSubgroup l') (hV : LeviSubgroup.IsGeometricUnipotentRadical iV)
    {ψ : E → ℂ} (hψ : IsLeftInvariantUnder (parabolicCoverSubgroup σ iV l' jV) ψ)
    (hψ' : IsLeftInvariantUnder (parabolicCoverSubgroup σ iV l' jV')
      (fun x => ψ ((σ (rationalInnerPoint F G s))⁻¹ * x)))
    (mu : ComplexCharacterParameter F Q) (g : E) :
    eisensteinSeries hK' π σ (fun x => ψ ((σ (rationalInnerPoint F G s))⁻¹ * x)) mu g =
      hK'.heightPower mu (innerAdelicPoint F G s) * eisensteinSeries hK π σ ψ mu g := by
  let t := innerAdelicPoint F G s
  let a := rationalInnerPoint F G s
  let b := σ a
  let q' := q ≫ (G.innerIso s).hom
  let ψ' := fun x => ψ (b⁻¹ * x)
  have hb : π b = t := hσ a
  have hmap : (map F Q G q').toMonoidHom = (MulAut.conj t).toMonoidHom.comp (map F Q G q).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change map F Q G (q ≫ (G.innerIso s).hom) x = t * map F Q G q x * t⁻¹
    rw [map_comp_apply_of_hom]
    exact affinePointsTarget_innerIso_hom F G s _
  have hparabolic (x : rationalSubgroup F G) :
      a * x * a⁻¹ ∈ parabolicRationalSubgroup F q' ↔ x ∈ parabolicRationalSubgroup F q := by
    unfold parabolicRationalSubgroup
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    change (MulAut.conj t) (x : AdelicGroupPoints F G) ∈ (rationalSubgroup F Q).map (map F Q G q').toMonoidHom ↔
      (x : AdelicGroupPoints F G) ∈ (rationalSubgroup F Q).map (map F Q G q).toMonoidHom
    rw [hmap, ← Subgroup.map_map, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
  let e : ParabolicRationalCosets F q ≃ ParabolicRationalCosets F q' :=
    Quotient.congr (Equiv.mulLeft a) fun x y => by
      simp only [QuotientGroup.rightRel_apply, Equiv.coe_mulLeft]
      rw [show (a * y) * (a * x)⁻¹ = a * (y * x⁻¹) * a⁻¹ by group, hparabolic]
  obtain ⟨_, hHeight⟩ := eisensteinConjugateParabolicHeight F G Q q s K hK
  have hterm (x : ParabolicRationalCosets F q) :
      parameterTwist hK' π ψ' mu (σ (e x).out * g) =
        hK'.heightPower mu t * parameterTwist hK π ψ mu (σ x.out * g) := by
    induction x using Quotient.inductionOn with
    | _ v =>
      change parameterTwist hK' π ψ' mu (σ (Quotient.mk _ (a * v)).out * g) =
        hK'.heightPower mu t * parameterTwist hK π ψ mu (σ (Quotient.mk _ v).out * g)
      rw [parameterTwist_eq_of_representative hK' hσ hjV' hψ' hl' hV mu g _ (a * v) rfl,
        parameterTwist_eq_of_representative hK hσ hjV hψ hl' hV mu g _ v rfl, map_mul, mul_assoc]
      change ψ (b⁻¹ * (b * (σ v * g))) * hK'.heightPower mu (π (b * (σ v * g))) = _
      rw [inv_mul_cancel_left, map_mul, hb, hHeight]
      simp only [parameterTwist]
      ring
  unfold eisensteinSeries
  calc
    _ = ∑' x : ParabolicRationalCosets F q, parameterTwist hK' π ψ' mu (σ (e x).out * g) :=
      (e.tsum_eq _).symm
    _ = _ := by simp_rw [hterm]; rw [tsum_mul_left]

end ConjugateSeries

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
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
  (proj : Q ⟶ M') (n s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
  [IsClosedImmersion (q ≫ (G.innerIso s).hom).hom.hom.left]
  [IsClosedImmersion (iV ≫ q ≫ (G.innerIso s).hom).hom.hom.left]
  [Mono (r'.compAmbientIso (G.innerIso s)).data.i.hom.hom.left]
  [Fintype (relativeWeylGroup (r'.compAmbientIso (G.innerIso s)).data.i)]
  [Mono (CommGroupScheme.groupHom (r'.compAmbientIso (G.innerIso s)).data.f).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hKQ : IsIwasawaCompact q K)
  (hKQ' : IsIwasawaCompact (q ≫ (G.innerIso s).hom) K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* AdelicGroupPoints F G) (σ : rationalSubgroup F G →* E)
  (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E)
  (jV' : parabolicUnipotentImage F (q ≫ (G.innerIso s).hom) iV →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- Conjugating the target parabolic by a rational point preserves the covering
family comparison when the representative is multiplied on the left by that point. -/
def CoverEisensteinFamilyConjugateTargetStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  have := ‹IsTopologicalGroup E›
  have := ‹IsAffineHom G.X.hom›
  IsWeylConjugation p l q l' n c → LeviSubgroup.IsGeometricUnipotentRadical iU →
  LeviSubgroup.IsGeometricUnipotentRadical iV → IsRationalLeviSubgroup l' →
  IsFiniteCentralCovering π → IsRationalLift π σ →
    IsUnipotentLift π σ _ jU → IsUnipotentLift π σ _ jV → IsUnipotentLift π σ _ jV' →
  CoverFamilyRegularComparison.{u, v, w, z} iU l r hA hT iV l' (r'.compAmbientIso (G.innerIso s)) hA' hT'
    proj (s * n) c hK hKQ' π σ jU jV' rho hsmooth hcalc →
  CoverFamilyRegularComparison.{u, v, w, z} iU l r hA hT iV l' r' hA' hT'
    proj n c hK hKQ π σ jU jV rho hsmooth hcalc

set_option maxHeartbeats 8500000 in
theorem coverEisensteinFamilyConjugateTarget : CoverEisensteinFamilyConjugateTargetStatement.{u, v, w, z}
    r hA hT r' hA' hT' proj n s c hK hKQ hKQ' π σ jU jV jV' rho hsmooth hcalc := by
  intro hw hU hV hl hπ hσ hjU hjV hjV' hcmp Ix _ φ b Db hφ hb EP DP hEP hEPreg Jx _ ψ coeff Dc hψ hcoeff hMreg R
  classical
  let a₀ := rationalInnerPoint F G s
  let g₀ := σ a₀
  let t := innerAdelicPoint F G s
  let : LocallyOfFiniteType V.X.hom := by let := hV.1.smooth; infer_instance
  have hSub : parabolicCoverSubgroup σ iV l' jV' =
      (parabolicCoverSubgroup σ iV l' jV).map (MulAut.conj g₀).toMonoidHom :=
    coverParabolicSubgroupConjugation jV jV' s (Iso.refl _) rfl (by simp [Category.assoc])
      hV.1.isUnipotent inferInstance hπ hσ hjV hjV'
  let ψ' (i : Jx) (g : E) := ψ i (g₀⁻¹ * g)
  have hψ' (i : Jx) : IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iV l' jV')
      (K.comap (ofInfinite F G).toMonoidHom) rho (ψ' i) := by
    refine ⟨?_, (hψ i).2.1.leftTranslate g₀⁻¹, (hψ i).2.2.1.leftTranslate g₀⁻¹,
      IsCenterFinite.leftTranslate hsmooth hcalc (hψ i).2.2.2.1 g₀⁻¹,
      (hψ i).2.2.2.2.leftTranslate g₀⁻¹⟩
    intro x hx g
    rw [hSub] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change ψ i (g₀⁻¹ * ((g₀ * y * g₀⁻¹) * g)) = ψ i (g₀⁻¹ * g)
    rw [show g₀⁻¹ * ((g₀ * y * g₀⁻¹) * g) = y * (g₀⁻¹ * g) by group, (hψ i).1 y hy]
  let W := weylParameter l c proj
  let ℓ := (complexParameterPairingAt (hKQ'.height t)).comp (-W)
  let coeff' (i : Jx) (lam : ComplexCharacterParameter F P) := coeff i lam * Complex.exp (ℓ lam)
  have hcoeff' (i : Jx) : IsMeromorphicInCoordinatesOn (coeff' i) Dc := (hcoeff i).mul_exp ℓ
  have hFactor (lam : ComplexCharacterParameter F P) : Complex.exp (ℓ lam) = hKQ'.heightPower (-W lam) t := rfl
  have hOper (i : Ix) (lam : ComplexCharacterParameter F P) (g : E) :
      intertwiningOperator hK hKQ' π σ iU l iV jV' c proj (s * n) (φ i) lam g =
        Complex.exp (ℓ lam) * intertwiningOperator hK hKQ π σ iU l iV jV c proj n (φ i) lam (g₀⁻¹ * g) := by
    obtain ⟨_, _, _, hEq⟩ := coverIntertwiningConjugateTarget F G P M U Q M' V p iU l q iV l' proj n s c
      hw hU hV.1.isUnipotent E π σ jU jV jV' hπ hσ hjU hjV hjV' K hK hKQ (φ i)
      (fun x => (hφ i).1 (jU x) (Subgroup.mem_sup_left ⟨x, rfl⟩))
    have he := hEq lam (g₀⁻¹ * g)
    change _ = hKQ'.heightPower (-W lam) (π g₀) * _ at he
    rw [show σ a₀ * (g₀⁻¹ * g) = g by change g₀ * (g₀⁻¹ * g) = g; group] at he
    rw [show π g₀ = t from hσ a₀] at he
    rw [hFactor]
    exact he
  obtain ⟨Rm, hRm⟩ := hMreg
  have hMreg' : ∃ T : ℝ, ∀ lam, r.IsRegularParameter hA hT T lam → ∀ g,
      ∑ i, b i lam * intertwiningOperator hK hKQ' π σ iU l iV jV' c proj (s * n) (φ i) lam g =
        ∑ i, coeff' i lam * ψ' i g := by
    refine ⟨Rm, fun lam hlam g => ?_⟩
    calc
      _ = Complex.exp (ℓ lam) * ∑ i, b i lam *
          intertwiningOperator hK hKQ π σ iU l iV jV c proj n (φ i) lam (g₀⁻¹ * g) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hOper]; ring
      _ = _ := by
        rw [hRm lam hlam (g₀⁻¹ * g), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [coeff', ψ']; ring
  obtain ⟨m, e, O, hO, hne, hEq⟩ := hcmp φ b Db hφ hb EP DP hEP hEPreg ψ' coeff' Dc hψ' hcoeff' hMreg' R
  refine ⟨m, e, O, hO, hne, fun x hx => ⟨?_, fun g => ?_⟩⟩
  · exact (eisensteinRegularityAmbientTransport F G G Q M' A' q l' a' r' (G.innerIso s) hA' hT' R
      (W (e x))).mp (hEq x hx).1
  · rw [(hEq x hx).2 g]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hSeries := coverEisensteinSeries_conjugateParabolic s hKQ hKQ' hσ hjV hjV' hl hV
      (hψ i).1 (hψ' i).1 (W (e x)) g
    change coeff' i (e x) * eisensteinSeries hKQ' π σ (ψ' i) (W (e x)) g = _
    change eisensteinSeries hKQ' π σ (ψ' i) (W (e x)) g = _ at hSeries
    rw [hSeries]
    simp only [coeff', hFactor]
    linear_combination (coeff i (e x) * eisensteinSeries hKQ π σ (ψ i) (W (e x)) g) *
      hKQ'.heightPower_neg_mul (W (e x)) t

end Langlands.Covering.CentralCover

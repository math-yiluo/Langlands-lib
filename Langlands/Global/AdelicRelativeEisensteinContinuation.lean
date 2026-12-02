import Langlands.Global.AdelicNestedParabolicParameterRestriction
import Langlands.Global.AdelicNormalizedLeviSliceBasis
import Langlands.Global.AdelicSquareIntegrableHeightExpansion
import Langlands.Global.AdelicSpectralTransformInputs
import Langlands.Global.AdelicEisensteinImaginaryContinuation
import Langlands.Global.AdelicEisensteinFiniteCompactOperatorComparison
import Langlands.Global.AdelicEisensteinConvergenceProof
import Langlands.Global.AdelicEisensteinRegularRegion
import Langlands.Global.AdelicEisensteinUnitaryExponentReduction
import Langlands.Analysis.Meromorphic.SurjectiveParameterPullback

/-! # Continuing relative Eisenstein series by the target Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Group.RelativeWeylIndexing

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {J₁ J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam J₁ J)
  [IsAffine t.P.X.left] [LocallyOfFiniteType t.P.X.hom] [IsClosedImmersion t.p.hom.hom.left]
  [IsAffine t.M.X.left] [LocallyOfFiniteType t.M.X.hom]
  {K : Subgroup (AdelicGroupPoints F G)} {KM : Subgroup (AdelicGroupPoints F (fam.M J))}
  (hK : IsIwasawaCompact (t.inclusion ≫ fam.p J) K) (hKJ : IsIwasawaCompact (fam.p J) K)
  (hKM : IsIwasawaCompact t.p KM)

local notation "M" => fam.M J
local instance : LocallyOfFiniteType (M).X.hom :=
  ((fam.isCompatible J).levi.isClosedSubgroup.comp
    (fam.isCompatible J).parabolic.isClosedSubgroup).locallyOfFiniteType

local notation "P" => fam.P J
local notation "P₁" => fam.P J₁
local notation "GA" => AdelicGroupPoints F G
local notation "MA" => AdelicGroupPoints F M
local notation "Param[" H "]" => ComplexCharacterParameter F H
local notation "mG" => map F M G (fam.l J ≫ fam.p J)
local notation "uG" => map F (fam.U J) G (fam.iU J ≫ fam.p J)
local notation "πC" => parameterRestrict (F := F) t.ambientParabolicHom
local notation "slice" => normalizedLeviValue (fam.p J) (fam.l J)
local notation "scale" => fun m : MA =>
  parameterPower F P (halfModulusParameter F P) (map F M P (fam.l J) m)

private theorem exists_leviCompactDecomposition (hKJ : IsIwasawaCompact (fam.p J) K) (g : GA) :
    ∃ (u : AdelicGroupPoints F (fam.U J)) (m : MA) (k : K), g = uG u * (mG m * k.val) := by
  let r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J) :=
    ⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩
  let : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
    Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication r fam.connectedReductive
      (fam.isUnipotentRadical J)
  obtain ⟨q, k, hk, rfl⟩ := hKJ.exists_eq g
  let u : AdelicGroupPoints F (fam.U J) := radicalComponent (fam.l J) (fam.iU J) q⁻¹
  let m : MA := leviComponent (fam.l J) (fam.iU J) q⁻¹
  have he : map F M P (fam.l J) m * map F (fam.U J) P (fam.iU J) u = q⁻¹ :=
    leviComponent_mul_radicalComponent (fam.l J) (fam.iU J) q⁻¹
  have hq : q = map F (fam.U J) P (fam.iU J) u⁻¹ * map F M P (fam.l J) m⁻¹ := by
    simpa only [mul_inv_rev, map_inv, inv_inv] using (congrArg Inv.inv he).symm
  refine ⟨u⁻¹, m⁻¹, ⟨k, hk⟩, ?_⟩
  rw [hq, map_mul, ← map_comp_apply_of_hom, ← map_comp_apply_of_hom, mul_assoc]

omit [IsAffine t.P.X.left] [LocallyOfFiniteType t.P.X.hom] [IsClosedImmersion t.p.hom.hom.left]
    [IsAffine t.M.X.left] [LocallyOfFiniteType t.M.X.hom] in
private theorem relativeTerm_mul_outerRadical {f : GA → ℂ}
    (hf : ∀ u : AdelicGroupPoints F (fam.U J), ∀ g, f (uG u * g) = f g)
    (u : AdelicGroupPoints F (fam.U J)) (g : GA) (d : t.RelativeCosets) :
    f ((d.out : GA) * (uG u * g)) = f ((d.out : GA) * g) := by
  obtain ⟨q, hq⟩ := (d.out : rationalImage F (fam.p J)).property
  let y := rational F P q
  let X := (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F (Adeles F)))
  have hnormal : y * map F (fam.U J) P (fam.iU J) u * y⁻¹ ∈
      (SubgroupFunctor.range (fam.iU J)).carrier X :=
    (fam.isUnipotentRadical J).1.isNormal X y _ (Subgroup.mem_top _) ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp hnormal
  change map F (fam.U J) P (fam.iU J) v = y * map F (fam.U J) P (fam.iU J) u * y⁻¹ at hv
  have hq' : map F P G (fam.p J) y = (d.out : GA) := hq
  have he : uG v = (d.out : GA) * uG u * (d.out : GA)⁻¹ := by
    simpa only [← map_comp_apply_of_hom, map_mul, map_inv, hq'] using
      congrArg (map F P G (fam.p J)) hv
  rw [show (d.out : GA) * (uG u * g) = uG v * ((d.out : GA) * g) by rw [he]; group, hf]

variable {A : CommGroupScheme (Spec (CommRingCat.of F))} (a : A.toGrp ⟶ t.M)
  (r : ParabolicRootPresentation t.p t.l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsM : SmoothOfRelativeDimension d (fam.M J).X.hom)

local notation "rhom" => rho.restrict (fam.l J ≫ fam.p J)
local notation "calcM" => adelicDifferentialCommutator_of_smooth F M hsM

set_option maxHeartbeats 4000000 in
/-- Ordinary continuations of finitely many normalized slices give the relative
continuation in the smaller ambient parabolic's parameters. The output includes
its regular equality and summability, and the Levi evaluation formula on the
common domain of holomorphy. -/
def RelativeEisensteinContinuationStatement : Prop :=
  have := ‹IsClosedImmersion t.p.hom.hom.left›;
    EisensteinImaginaryContinuationStatement →
    J₁ ≤ J →
    IsIwasawaCompact (fam.p J) K →
    IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F M KM →
    IsClosedSubgroup rhom → (∀ m ∈ KM, mG m ∈ K) →
    ∀ (ψ : GA → ℂ),
      IsAdelicSmoothFunction F G ψ →
      IsInfiniteSubgroupFiniteFunction F G (K.comap (ofInfinite F G).toMonoidHom) ψ →
      IsLeftInvariantUnder F G (rationalImage F (t.inclusion ≫ fam.p J)) ψ →
      (∀ u : AdelicGroupPoints F (fam.U J), ∀ g, ψ (uG u * g) = ψ g) →
      (∀ k : K, IsSquareIntegrableInducedForm KM hKM.isCompact rhom hsM calcM
        t.p t.iU t.l (fun m => slice ψ m k.val)) →
      ∃ (n : ℕ) (v : Fin n → MA → ℂ) (Fv : Fin n → Param[t.P] → MA → ℂ) (Dv : Set Param[t.P])
        (C : K → Fin n → ℂ) (S : Param[P₁] → GA → ℂ) (D : Set Param[P₁]),
        (∀ i, IsSquareIntegrableInducedForm KM hKM.isCompact rhom hsM calcM t.p t.iU t.l (v i)) ∧
        IsEisensteinContinuation hKM r hA hT v Fv Dv ∧
        (∀ i, Continuous (fun k => C k i)) ∧
        Set.range (imaginaryParameter F P₁) ⊆ D ∧
        (∀ g, IsMeromorphicInCoordinatesOn (fun lam => S lam g) D) ∧
        (∀ lam ∈ D, ∀ (u : AdelicGroupPoints F (fam.U J)) (m : MA) (k : K),
          S lam (uG u * (mG m * k.val)) = scale m * ∑ i, C k i * Fv i (πC lam) m) ∧
        ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R (πC lam) →
          S lam = t.relativeEisensteinSeries (hK.parameterTwist ψ lam) ∧
          t.HasSummableRelativeSeries (hK.parameterTwist ψ lam)

set_option maxHeartbeats 6600000 in
theorem relativeEisensteinContinuation :
    t.RelativeEisensteinContinuationStatement hK hKM a r hA hT rho hsM := by
  classical
  intro hcont hle hKJ hKmax hKMmax hrho hMK ψ hs hfin hrat hu hψ
  let hM := (fam.isCompatible J).levi.isConnectedReductive
  let : IsAffineHom (M).X.hom := hM.isAffineHom
  let : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J
  let : IsClosedImmersion (t.inclusion ≫ fam.p J).hom.hom.left := by
    rw [t.inclusion_comp]
    exact fam.isClosedImmersion_p J₁
  let r₁ : ParabolicRootPresentation (fam.p J₁) (fam.l J₁) (fam.a J₁) :=
    ⟨⟨fam.T, fam.i, fam.ν, J₁.val, fam.f J₁⟩, fam.isCompatible J₁⟩
  let : FiniteDimensional ℂ Param[P₁] := finiteDimensional_complexCharacterParameter r₁ fam.connectedReductive
  obtain ⟨n, k₀, C, hC, hB⟩ := normalizedLeviSliceBasis (fam.p J) (fam.l J) hKmax ψ hs hfin
  let v (i : Fin n) : MA → ℂ := fun m => slice ψ m (k₀ i).val
  have hv (i : Fin n) := hψ (k₀ i)
  obtain ⟨Fv, Dv, hDimag, hE, hEreg⟩ := hcont F M t.P t.M t.U A t.p t.iU t.l a r hA hT
    hM t.unipotentRadical KM hKM rhom hsM calcM hKMmax hrho n v hv
  let D₀ : Set Param[P₁] := if n = 0 then Set.univ else πC ⁻¹' Dv
  have hD₀ : IsOpenDenseInCoordinates D₀ := by
    by_cases hn : n = 0
    · simpa only [D₀, hn, ite_true] using (isOpenDenseInCoordinates_univ (X := Param[P₁]))
    · have hi := surjectiveMeromorphicParameterPullback Param[P₁] Param[t.P] πC
        t.parameterRestrict_ambientParabolicHom_surjective _ Dv
        (hE ⟨0, Nat.pos_of_ne_zero hn⟩ 1)
      simpa only [D₀, hn, ite_false] using hi.isOpenDenseInCoordinates
  have hDimag₀ : Set.range (imaginaryParameter F P₁) ⊆ D₀ := by
    rintro lam ⟨x, rfl⟩
    by_cases hn : n = 0
    · simp [D₀, hn]
    · simp only [D₀, hn, ite_false, Set.mem_preimage, t.ambientParabolicHom_imaginaryParameter]
      exact hDimag ⟨_, rfl⟩
  have hcoef (i : Fin n) (m : MA) : IsMeromorphicInCoordinatesOn
      (fun lam : Param[P₁] => Fv i (πC lam) m) D₀ := by
    have hn : n ≠ 0 := Nat.ne_zero_of_lt i.isLt
    simpa only [D₀, hn, ite_false, Function.comp_def] using
      surjectiveMeromorphicParameterPullback Param[P₁] Param[t.P] πC
        t.parameterRestrict_ambientParabolicHom_surjective _ Dv (hE i m)
  let W (m : MA) (k : K) (lam : Param[P₁]) := scale m * ∑ i, C k i * Fv i (πC lam) m
  have hW (m : MA) (k : K) : IsMeromorphicInCoordinatesOn (W m k) D₀ := by
    apply UnitaryExponent.isMeromorphicInCoordinatesOn_mul_entire
      (c := fun _ => scale m) (fun _ _ => differentiable_const _)
    apply UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum Finset.univ hD₀
    exact fun i _ => UnitaryExponent.isMeromorphicInCoordinatesOn_mul_entire
      (c := fun _ => C k i) (fun _ _ => differentiable_const _) (hcoef i m)
  choose RG hRG using hEreg
  have hsum0 (i : Fin n) := eisensteinAbsoluteConvergence.exists_summable_eisensteinTerm
    r hA hT hM t.unipotentRadical hKM rhom hsM calcM hKMmax hrho (hv i).1
  choose RS hRS using hsum0
  let R : ℝ := ∑ i, max (max (RG i) (RS i)) 0
  have hR (i : Fin n) : max (RG i) (RS i) ≤ R :=
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun i => max (max (RG i) (RS i)) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ i))
  have hterm (lam : Param[P₁]) (hlam : r.IsRegularParameter hA hT R (πC lam)) (m : MA) (k : K) :
      W m k lam = t.relativeEisensteinSeries (hK.parameterTwist ψ lam) (mG m * k.val) ∧
      Summable (fun c : t.RelativeCosets => hK.parameterTwist ψ lam ((c.out : GA) * (mG m * k.val))) := by
    let φ := fun x => slice ψ x k.val
    have he (c : ParabolicRationalCosets F t.p) : hKM.eisensteinTerm φ (πC lam) m c =
        ∑ i, C k i * hKM.eisensteinTerm (v i) (πC lam) m c := by
      simp only [IsIwasawaCompact.eisensteinTerm, IsIwasawaCompact.parameterTwist, φ, hB k,
        Finset.sum_mul, mul_assoc, v]
    have hsum (i : Fin n) := hRS i _ (isRegularParameter_mono r hA hT
      ((le_max_right _ _).trans (hR i)) hlam) m
    have hsumφ : Summable (hKM.eisensteinTerm φ (πC lam) m) := by
      rw [funext he]
      exact summable_sum (s := Finset.univ) (fun i _ => (hsum i).mul_left _)
    have hinner : hKM.eisensteinSeries φ (πC lam) m =
        ∑ i, C k i * Fv i (πC lam) m := by
      unfold IsIwasawaCompact.eisensteinSeries
      simp only [he]
      rw [Summable.tsum_finsetSum]
      · simp only [tsum_mul_left]
        apply Finset.sum_congr rfl
        intro i _
        rw [hRG i _ (isRegularParameter_mono r hA hT ((le_max_left _ _).trans (hR i)) hlam)]
        rfl
      · exact fun i _ => (hsum i).mul_left _
    obtain ⟨hc, hcs⟩ := t.relativeEisensteinLeviComparison hK hKM hMK ψ hrat lam m k
    exact ⟨(congrArg (scale m * ·) hinner.symm).trans hc.symm, hcs hsumφ⟩
  have hunip (lam : Param[P₁]) (u : AdelicGroupPoints F (fam.U J)) (g : GA) :
      hK.parameterTwist ψ lam (uG u * g) = hK.parameterTwist ψ lam g := by
    have hrads := fam.radical_le_of_le hle
    obtain ⟨u', hu'⟩ := SubgroupFunctor.mem_range.mp (hrads _ (SubgroupFunctor.mem_range.mpr ⟨u, rfl⟩))
    change map F (fam.U J₁) G (fam.iU J₁ ≫ fam.p J₁) u' = uG u at hu'
    let h₁ : fam.U J₁ ⟶ P₁ := fam.iU J₁
    have hfactor : map F (fam.U J₁) G (h₁ ≫ t.inclusion ≫ fam.p J) u' = uG u := by
      rw [t.inclusion_comp]
      exact hu'
    rw [IsIwasawaCompact.parameterTwist, hu, ← hfactor, IsIwasawaCompact.parameterTwist]
    rw [hK.heightPower_unipotent_mul (fam.isUnipotentRadical J₁).1.isUnipotent h₁ lam u' g]
  have hterm' (lam : Param[P₁]) (hlam : r.IsRegularParameter hA hT R (πC lam))
      (u : AdelicGroupPoints F (fam.U J)) (m : MA) (k : K) :
      W m k lam = t.relativeEisensteinSeries (hK.parameterTwist ψ lam) (uG u * (mG m * k.val)) ∧
      Summable (fun c : t.RelativeCosets =>
        hK.parameterTwist ψ lam ((c.out : GA) * (uG u * (mG m * k.val)))) := by
    have h := hterm lam hlam m k
    have he := t.relativeTerm_mul_outerRadical (hunip lam) u (mG m * k.val)
    simp only [relativeEisensteinSeries, he]
    exact h
  choose u m k he using (exists_leviCompactDecomposition (fam := fam) (J := J) hKJ)
  let S (lam : Param[P₁]) (g : GA) := W (m g) (k g) lam
  have hS (g : GA) : IsMeromorphicInCoordinatesOn (fun lam => S lam g) D₀ := hW _ _
  have hSreg (lam : Param[P₁]) (hlam : r.IsRegularParameter hA hT R (πC lam)) (g : GA) :
      S lam g = t.relativeEisensteinSeries (hK.parameterTwist ψ lam) g ∧
      Summable (fun c : t.RelativeCosets => hK.parameterTwist ψ lam ((c.out : GA) * g)) := by
    have hh := hterm' lam hlam (u g) (m g) (k g)
    rw [← he g] at hh
    exact hh
  refine ⟨n, v, Fv, Dv, C, S, D₀, hv, ⟨hDimag, hE, fun i => ⟨RG i, hRG i⟩⟩, hC, hDimag₀, hS, ?_, ?_⟩
  · intro lam hlam u m k
    obtain ⟨l, ⟨e⟩⟩ := exists_complexParameterEquiv fam.connectedReductive (fam.isCompatible J₁).parabolic
    obtain ⟨l', ⟨e'⟩⟩ := exists_complexParameterEquiv hM r.isCompatible.parabolic
    let L := e'.symm.toLinearMap.comp ((πC).comp e.toLinearMap)
    let O := {z : Fin l → ℂ | r.IsRegularParameter hA hT R (πC (e z))}
    have hO : IsOpen O := by
      have heq : O = L ⁻¹' {z | r.IsRegularParameter hA hT R (e' z)} := by
        ext z
        simp [O, L]
      rw [heq]
      exact (r.isOpen_regularParameter_inCoordinates hA hT R e').preimage
        L.toContinuousLinearMap.continuous
    have hne : O.Nonempty := by
      obtain ⟨z, hz⟩ := r.nonempty_regularParameter_inCoordinates hA hT R e'
      obtain ⟨y, hy⟩ := t.parameterRestrict_ambientParabolicHom_surjective (e' z)
      exact ⟨e.symm y, by simpa only [O, Set.mem_ofPred_eq, e.apply_symm_apply, hy] using hz⟩
    let g := uG u * (mG m * k.val)
    have eq := (hS g).eqOn_of_eqOn_open (hW m k) e hO hne (fun z hz =>
      ((hSreg (e z) hz.1 g).1).trans (hterm' (e z) hz.1 u m k).1.symm)
    exact eq ⟨hlam, hlam⟩
  · exact ⟨R, fun lam hlam => ⟨funext (fun g => (hSreg lam hlam g).1),
      fun g => (hSreg lam hlam g).2⟩⟩

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

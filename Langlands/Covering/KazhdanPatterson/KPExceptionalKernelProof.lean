import Langlands.Covering.KazhdanPatterson.KPBorelJacquetKernelImage
import Langlands.Covering.KazhdanPatterson.KPExceptionalKernelStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageStatement
import Langlands.Group.GL.InversionRoots
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootData
import Langlands.Covering.KazhdanPatterson.KPIntertwinerNonvanishing
import Langlands.Covering.KazhdanPatterson.KPIntertwiningConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPIntertwiningRationalityProof
import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelJacquetProof
import Langlands.Covering.KazhdanPatterson.KPRegularizedIntertwinerComposition
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageKernels
import Langlands.Covering.KazhdanPatterson.KPPrincipalBorelAdjunctionProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalImageProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof

/-!
# Kazhdan–Patterson, Theorem I.2.9(c), (d)

At an exceptional inducing datum `P` with `Q = P^{w₀}`, the image of the longest standard
integral `I₀ : V(P) → V(Q)` is the intersection of the kernels of the pole-cleared simple
operators at `Q` (part (c)), and its kernel is the sum of the images of the pole-cleared simple
operators into `V(P)` (part (d)).

Both parts apply the Borel Jacquet criterion of `KPBorelJacquetKernelImage`. Part (c) uses
Theorem I.2.9(e) through `comp_eq_zero_of_kpNormalizedJacquet_image_iso` and the
length-additive composition of pole-cleared operators. Part (d) uses the convergent standard
integrals and the nonvanishing of their composites with pole-cleared simple operators.
-/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation permutationInversionCount simpleReflection)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open ClosedSemidirect (trivialRadicalCharacter)

attribute [local instance] trivialCoefficientAction

universe u

private theorem exists_ne_zero_of_isIrreducible'' {M V : Type*} [Group M]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ M V} (hρ : ρ.IsIrreducible) :
    ∃ v : V, v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
  apply Subrepresentation.toSubmodule_injective
  ext v
  simp [hcon v]

/-! ### Simple descents and ascents -/

/-- A permutation other than the identity has a right descent at a simple reflection. -/
theorem exists_simpleSwap_descent {s : ℕ} {w : Equiv.Perm (Fin (s + 1))} (hw : w ≠ 1) :
    ∃ i : Fin s, permutationInversionCount (s + 1) (w * simpleSwap i) + 1 =
      permutationInversionCount (s + 1) w := by
  have hd : ∃ i : Fin s, w i.succ < w i.castSucc := by
    by_contra h
    push Not at h
    apply hw
    have hmono : StrictMono w := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      refine lt_of_le_of_ne (h i) fun he => ?_
      exact absurd (w.injective he) (Fin.castSucc_lt_succ (i := i)).ne
    exact Equiv.ext fun i => congrFun hmono.eq_id i
  obtain ⟨i, hi⟩ := hd
  exact ⟨i, GeneralLinear.permutationInversionCount_mul_simpleReflection
    (k := i.castSucc) (k' := i.succ) (by simp) hi⟩

/-- A permutation other than the order reversal has a right ascent at a simple reflection. -/
theorem exists_simpleSwap_ascent {s : ℕ} {w : Equiv.Perm (Fin (s + 1))}
    (hw : w ≠ Fin.revPerm) :
    ∃ i : Fin s, permutationInversionCount (s + 1) (w * simpleSwap i) =
      permutationInversionCount (s + 1) w + 1 := by
  have hd : ∃ i : Fin s, w i.castSucc < w i.succ := by
    by_contra h
    push Not at h
    apply hw
    have hmono : StrictMono (w * (Fin.revPerm : Equiv.Perm (Fin (s + 1)))) := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      have hi := h (Fin.rev i)
      have e1 : (Fin.rev i).succ = Fin.rev i.castSucc := by
        ext; simp [Fin.val_rev]; omega
      have e2 : (Fin.rev i).castSucc = Fin.rev i.succ := by
        ext; simp [Fin.val_rev]
      rw [e1, e2] at hi
      refine lt_of_le_of_ne hi fun he => ?_
      have := Fin.rev_injective (w.injective he)
      exact absurd this (Fin.castSucc_lt_succ (i := i)).ne
    have h1 : w * (Fin.revPerm : Equiv.Perm (Fin (s + 1))) = 1 := Equiv.ext fun i => congrFun hmono.eq_id i
    calc w = w * Fin.revPerm * Fin.revPerm := by
          rw [mul_assoc, show (Fin.revPerm : Equiv.Perm (Fin (s + 1))) * Fin.revPerm = 1 from
            Equiv.ext fun i => Fin.rev_rev i, mul_one]
      _ = Fin.revPerm := by rw [h1, one_mul]
  obtain ⟨i, hi⟩ := hd
  have hi' : (w * simpleSwap i) i.succ < (w * simpleSwap i) i.castSucc := by
    simpa [simpleSwap, Equiv.Perm.mul_apply] using hi
  have h := GeneralLinear.permutationInversionCount_mul_simpleReflection
    (k := i.castSucc) (k' := i.succ) (by simp) hi'
  have hss : w * simpleSwap i * simpleReflection i.castSucc i.succ = w := by
    simp [simpleSwap, simpleReflection, mul_assoc]
  rw [hss] at h
  exact ⟨i, h.symm⟩

/-- A simple reflection has length one. -/
theorem permutationInversionCount_simpleSwap {s : ℕ} (i : Fin s) :
    permutationInversionCount (s + 1) (simpleSwap i) = 1 :=
  GeneralLinear.permutationInversionCount_simpleReflection (k := i.castSucc) (k' := i.succ)
    (by simp)

section JacquetImage

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-! ### Vanishing on an image with a single Jacquet exponent -/

/-- Let `I : V(R₀) → V(R)` be an intertwiner whose image has normalized Borel Jacquet module
isomorphic to the genuine torus representation of `R`. Then every intertwiner from `V(R)` to a
genuine principal series with a different central character vanishes on the image of `I`.
This is Kazhdan–Patterson, Lemma I.2.7 (`KPPrincipalBorelAdjunctionStatement`), applied to the
image of `I`: a nonzero map from the image to `V(R')` would embed the torus representation of
`R'`, on which the centre of the covered torus acts by the central character of `R'`, into a
module on which it acts by the central character of `R`. -/
theorem comp_eq_zero_of_kpNormalizedJacquet_image_iso
    (hAdj : KPPrincipalBorelAdjunctionStatement.{u})
    {R₀ R R' : KPPrincipalSeriesCharacter σ D ε} (I : KPPrincipalSeriesIntertwiner hn R₀ R)
    (hE : Nonempty ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).obj
      (kpPrincipalSeriesIntertwinerImage hn I) ≅ R.torusRepresentation))
    (J : KPPrincipalSeriesIntertwiner hn R R')
    (hne : R'.centralCharacter ≠ R.centralCharacter) :
    J.comp I = 0 := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (BlockShape.singletons r) σ
  obtain ⟨ψ⟩ := hE
  by_contra hJI
  have hex : ∃ v, J (I v) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hJI (Representation.IntertwiningMap.ext (LinearMap.ext fun v => hc v))
  obtain ⟨v, hv⟩ := hex
  let V := (R.principalSeries hn).obj
  let V' := (R'.principalSeries hn).obj
  let E := kpPrincipalSeriesIntertwinerImage hn I
  let hN := isHeisenbergType_leviPreimage_singletons σ hn
  have hLag (Q : KPPrincipalSeriesCharacter σ D ε) :=
    isLagrangian_of_isMaximalCommutative σ Q.maximal
  have hInj (Q : KPPrincipalSeriesCharacter σ D ε) :=
    injective_comp_inclusion_range_leviCoefficientInclusion σ ε
      (fun a => Q.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a))
      Q.character Q.coefficient (hN.le_of_isLagrangian (hLag Q))
  have hIrred (Q : KPPrincipalSeriesCharacter σ D ε) :
      Q.torusRepresentation.obj.representation.IsIrreducible :=
    isIrreducible_smoothInduced_lagrangian hN (hLag Q) Q.character (hInj Q) Q.continuous_character
  have hAct (Q : KPPrincipalSeriesCharacter σ D ε)
      (z : Subgroup.center (leviPreimage (BlockShape.singletons r) σ))
      (t : Q.torusRepresentation.obj) :
      Q.torusRepresentation.obj.representation z t = (Q.centralCharacter z : ℂ) • t :=
    smoothInduced_lagrangian_apply_of_mem_center (hLag Q) Q.character z.property t
  have hτadm : R.torusRepresentation.obj.IsAdmissible := by
    have : FiniteDimensional ℂ R.torusRepresentation.obj :=
      finiteDimensional_smoothInduced_lagrangian hN (hLag R) R.character
    exact JacquetLanglands.isAdmissible_of_finiteDimensional R.torusRepresentation.obj.isSmooth
  have hVadm : V.IsAdmissible :=
    isAdmissible_kpNormalizedInduction σ D hn (BlockShape.singletons r) ε
      R.torusRepresentation hτadm
  have hEadm : E.obj.IsAdmissible :=
    isAdmissible_of_injective (SmoothRep.hom (SmoothRep.subtype V I.range))
      (SmoothRep.subtype_injective V I.range) hVadm
  let f : E.obj ⟶ V' := SmoothRep.subtype V I.range ≫ SmoothRep.ofHom J
  have hf : f ≠ 0 := by
    intro h0
    apply hv
    let x : I.range.toSubmodule := ⟨I v, v, rfl⟩
    have h1 : SmoothRep.hom f x = SmoothRep.hom (0 : E.obj ⟶ V') x := by rw [h0]
    exact h1
  obtain ⟨φ, hφ⟩ := (hAdj F r n σ D hn ε R' E.obj hEadm).mpr ⟨f, hf⟩
  obtain ⟨t, ht⟩ := exists_ne_zero_of_isIrreducible'' (hIrred R')
  let a := SmoothRep.hom ψ.hom.hom
  let b := SmoothRep.hom ψ.inv.hom
  have hba (x) : b (a x) = x :=
    congrArg (fun g => SmoothRep.hom g x) (ObjectProperty.isoHom_inv_id_hom ψ)
  let φ' : Representation.IntertwiningMap R'.torusRepresentation.obj.representation
      ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons r)).obj E).obj.representation :=
    SmoothRep.hom φ
  let c := a.comp φ'
  have hc0 : c t ≠ 0 := by
    intro h0
    have h2 : φ' t = 0 := by
      rw [← hba (φ' t)]
      change b (c t) = 0
      rw [h0, map_zero]
    exact ht (hφ (h2.trans (map_zero φ').symm))
  apply hne
  ext z
  have e := Representation.IntertwiningMap.isIntertwining _ _ c (z : M) t
  rw [hAct R' z t, map_smul, hAct R z (c t)] at e
  have h4 : (((R'.centralCharacter z : ℂˣ) : ℂ) - ((R.centralCharacter z : ℂˣ) : ℂ)) • c t = 0 := by
    rw [sub_smul, e, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right hc0)

end JacquetImage

/-! ### The kernel and image identities at exceptional data -/

section KernelImage

open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open MeasureTheory

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {s n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v}

private theorem simpleSwap_ne_one (i : Fin s) : simpleSwap i ≠ 1 := fun h =>
  (Fin.castSucc_lt_succ (i := i)).ne (Equiv.swap_eq_one_iff.mp h)

/-- Kazhdan–Patterson, Theorem I.2.9(c), from Lemma I.2.7 and Theorem I.2.9(e): at an exceptional
datum `P` with `Q = P^{w₀}`, the image of the longest standard integral `I₀ : V(P) → V(Q)` is
the intersection of the kernels of the pole-cleared simple operators `J_{s_i}(Q)`. -/
theorem kpExceptional_range_eq_iInf_ker (hAdj : KPPrincipalBorelAdjunctionStatement.{u})
    (hImg : KPExceptionalImageAtCover σ H c hn hA hσ)
    {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (P : KPPrincipalSeriesCharacter σ D ε)
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {g₀ : σ.Extension} (h₀ : projection σ g₀ = permutation (s + 1) F Fin.revPerm)
    {g : Fin s → σ.Extension} (hg : ∀ i, projection σ (g i) = permutation (s + 1) F (simpleSwap i))
    {μ₀ : @Measure (kpIntertwiningSubgroup σ D hn g₀) (kpIntertwiningBorel σ D hn g₀)}
    {μout : ∀ i, @Measure (kpIntertwiningSubgroup σ D hn (g i)) (kpIntertwiningBorel σ D hn (g i))}
    (hμ₀ : IsKPIntertwiningHaarMeasure σ D hn μF Fin.revPerm g₀ μ₀)
    (hμout : ∀ i, IsKPIntertwiningHaarMeasure σ D hn μF (simpleSwap i) (g i) (μout i))
    {I₀ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₀)}
    {Jout : ∀ i, KPPrincipalSeriesIntertwiner hn (P.weylTwist h₀)
      ((P.weylTwist h₀).weylTwist (hg i))}
    (hI₀ : HasKPIntertwiningIntegral hn P h₀ μ₀ I₀)
    (hJout : ∀ i, IsKPRegularizedIntertwinerAt hϖ hn (P.weylTwist h₀) H c hA hσ (hg i) (μout i)
      (Jout i)) :
    I₀.range = ⨅ i, (Jout i).ker := by
  let Q := P.weylTwist h₀
  have hRat := kpIntertwiningRationalityAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ
  have hord := ord_eq_one_of_isUniformizingElement hϖ
  have hreg : IsKPRegular σ Q.centralCharacter :=
    isKPRegular_kpWeylTwist_of_isKPExceptionalCharacter σ H c hA hσ P.centralCharacter hP h₀
  have hI : I₀ ≠ 0 := HasKPIntertwiningIntegral.ne_zero hn hμ₀.1 hI₀
  have hE : Nonempty ((kpNormalizedJacquet σ D hn ε (BlockShape.singletons (s + 1))).obj
      (kpPrincipalSeriesIntertwinerImage hn I₀) ≅ Q.torusRepresentation) :=
    ((hImg D ε P hP g₀ h₀ μ₀ hμ₀.1).2 I₀ hI₀).2.2
  have hJI (i : Fin s) : (Jout i).comp I₀ = 0 :=
    comp_eq_zero_of_kpNormalizedJacquet_image_iso hAdj I₀ hE (Jout i)
      (hreg (simpleSwap i) (g i) (hg i) (simpleSwap_ne_one i))
  refine range_eq_iInf_ker_of_kpBorelJacquet kpPrincipalBorelJacquet hAdj hreg I₀ hI Jout hJI ?_
  intro w hw
  obtain ⟨i, hi⟩ := exists_simpleSwap_descent hw
  obtain ⟨w', rfl⟩ : ∃ w', w = w' * simpleSwap i :=
    ⟨w * simpleSwap i, by rw [mul_assoc]; simp [simpleSwap]⟩
  have hww : w' * simpleSwap i * simpleSwap i = w' := by rw [mul_assoc]; simp [simpleSwap]
  rw [hww] at hi
  have hlen : permutationInversionCount (s + 1) (w' * simpleSwap i) =
      permutationInversionCount (s + 1) w' + permutationInversionCount (s + 1) (simpleSwap i) := by
    rw [permutationInversionCount_simpleSwap]
    exact hi.symm
  obtain ⟨g', hg'⟩ := projection_surjective σ (permutation (s + 1) F w')
  have h₁₂ : projection σ (g' * g i) = permutation (s + 1) F (w' * simpleSwap i) := by
    rw [map_mul, hg', hg i, map_mul]
  obtain ⟨μ₁, hμ₁⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn μF hμF w' g'
  obtain ⟨μ₁₂, hμ₁₂⟩ :=
    exists_kpIntertwiningNormalizedHaarMeasure σ D hn μF hμF (w' * simpleSwap i) (g' * g i)
  obtain ⟨R₁, hR₁⟩ := hRat (Q.weylTwist (hg i)) w' g' hg' ϖ hϖ μ₁ hμ₁.1
  obtain ⟨R₁₂, hR₁₂⟩ := hRat Q _ _ h₁₂ ϖ hϖ μ₁₂ hμ₁₂.1
  have hJ₁ : IsKPRegularizedIntertwinerAt hϖ hn (Q.weylTwist (hg i)) H c hA hσ hg' μ₁
      (kpUnramifiedIntertwinerAtOne hϖ hn (Q.weylTwist (hg i)) hg' R₁) := ⟨R₁, hR₁, rfl⟩
  have hJ₁₂ : IsKPRegularizedIntertwinerAt hϖ hn Q H c hA hσ h₁₂ μ₁₂
      (kpUnramifiedIntertwinerAtOne hϖ hn Q h₁₂ R₁₂) := ⟨R₁₂, hR₁₂, rfl⟩
  have hne := IsKPRegularizedIntertwinerAt.ne_zero hϖ hn H c hA hσ hμ₁₂.1 hJ₁₂
    (kpIntertwiningRegularizingFactor_kpWeylTwist_ne_zero_of_isKPExceptionalCharacter σ H c hA hσ
      P.centralCharacter hP h₀ hord _)
  rw [IsKPRegularizedIntertwinerAt.comp_of_length_add hϖ hn Q H c hA hσ hg' (hg i) h₁₂ hlen μF hμF
    hμ₁ (hμout i) hμ₁₂ (hJout i) hJ₁ hJ₁₂] at hne
  exact ⟨g' * g i, h₁₂, Q.weylTwist h₁₂, i, _, rfl, hne⟩

/-- Kazhdan–Patterson, Theorem I.2.9(d), from Lemma I.2.7 and Theorem I.2.6: at an exceptional
datum `P` with `Q = P^{w₀}`, the kernel of the longest standard integral `I₀ : V(P) → V(Q)` is the
sum of the images of the pole-cleared simple operators `J_{s_i}(P^{s_i}) : V(P^{s_i}) → V(P)`. -/
theorem kpExceptional_ker_eq_iSup_range (hAdj : KPPrincipalBorelAdjunctionStatement.{u})
    (hWeyl : KPNormalizedWeylIntertwiningAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ)
    {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (P : KPPrincipalSeriesCharacter σ D ε)
    (hP : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {g₀ : σ.Extension} (h₀ : projection σ g₀ = permutation (s + 1) F Fin.revPerm)
    {g : Fin s → σ.Extension} (hg : ∀ i, projection σ (g i) = permutation (s + 1) F (simpleSwap i))
    (hgi : ∀ i, projection σ (g i)⁻¹ = permutation (s + 1) F (simpleSwap i))
    {μ₀ : @Measure (kpIntertwiningSubgroup σ D hn g₀) (kpIntertwiningBorel σ D hn g₀)}
    {μin : ∀ i, @Measure (kpIntertwiningSubgroup σ D hn (g i)⁻¹)
      (kpIntertwiningBorel σ D hn (g i)⁻¹)}
    (hμ₀ : IsKPIntertwiningHaarMeasure σ D hn μF Fin.revPerm g₀ μ₀)
    (hμin : ∀ i, IsKPIntertwiningHaarMeasure σ D hn μF (simpleSwap i) (g i)⁻¹ (μin i))
    {I₀ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₀)}
    {Jin : ∀ i, KPPrincipalSeriesIntertwiner hn (P.weylTwist (hg i))
      ((P.weylTwist (hg i)).weylTwist (hgi i))}
    (hI₀ : HasKPIntertwiningIntegral hn P h₀ μ₀ I₀)
    (hJin : ∀ i, IsKPRegularizedIntertwinerAt hϖ hn (P.weylTwist (hg i)) H c hA hσ (hgi i)
      (μin i) (Jin i)) :
    I₀.ker = ⨆ i, (Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn (P.weylTwist (hg i)))
      (Jin i) (P.weylTwist_simple_inverse (hg i))).range := by
  have hRat := kpIntertwiningRationalityAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ
  have hord := ord_eq_one_of_isUniformizingElement hϖ
  have hreg : IsKPRegular σ P.centralCharacter :=
    isKPRegular_of_isKPExceptionalCharacter σ H c hA hσ P.centralCharacter hP
  have hI : I₀ ≠ 0 := HasKPIntertwiningIntegral.ne_zero hn hμ₀.1 hI₀
  have hVan (i : Fin s) :
      I₀.comp (Eq.ndrec (motive := KPPrincipalSeriesIntertwiner hn (P.weylTwist (hg i)))
        (Jin i) (P.weylTwist_simple_inverse (hg i))) = 0 :=
    HasKPIntertwiningIntegral.comp_regularized_simple_eq_zero hϖ hn H c hA hσ hRat hWeyl hP
      (P.weylTwist_simple_inverse (hg i)) hμ₀.1 hI₀ (hμin i).1 (hJin i)
  refine ker_eq_iSup_range_of_kpBorelJacquet kpPrincipalBorelJacquet hAdj hreg I₀ hI h₀ rfl _
    hVan ?_
  intro w hw
  obtain ⟨i, hi⟩ := exists_simpleSwap_ascent hw
  have hlen : permutationInversionCount (s + 1) (w * simpleSwap i) =
      permutationInversionCount (s + 1) w + permutationInversionCount (s + 1) (simpleSwap i) := by
    rw [permutationInversionCount_simpleSwap]
    exact hi
  obtain ⟨g', hg'⟩ := projection_surjective σ (permutation (s + 1) F w)
  obtain ⟨μ, hμ⟩ := exists_kpIntertwiningNormalizedHaarMeasure σ D hn μF hμF w g'
  obtain ⟨T, hT⟩ := kpIntertwiningConvergenceAtCover σ H c hn hA hσ D ε P w g' hg' ϖ hord
    (fun _ _ hab _ => norm_kpRootPowerCharacter_lt_one_of_isKPExceptionalCharacter σ H c hA hσ
      P.centralCharacter hP hord hab) μ hμ.1
  refine ⟨g', hg', P.weylTwist hg', i, T, rfl, ?_⟩
  exact HasKPIntertwiningIntegral.comp_regularized_ne_zero hϖ hn H c hA hσ hlen
    (P.weylTwist_simple_inverse (hg i)) hμ.1 (hμin i).1 hT (hJin i)
    (kpIntertwiningRegularizingFactor_kpWeylTwist_ne_zero_of_isKPExceptionalCharacter σ H c hA hσ
      P.centralCharacter hP (hg i) hord _)

/-- Kazhdan–Patterson, Theorem I.2.9(c) and (d) at a fixed cover, from Lemma I.2.7,
Theorem I.2.9(a), (b), (e) and Theorem I.2.6. -/
theorem kpExceptionalKernelAtCover_of_inputs (hAdj : KPPrincipalBorelAdjunctionStatement.{u})
    (hImg : KPExceptionalImageAtCover σ H c hn hA hσ)
    (hWeyl : KPNormalizedWeylIntertwiningAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ) :
    KPExceptionalKernelAtCover (σ := σ) (D := D) (ε := ε) hn H c hA hσ := by
  intro P hP g₀ h₀ g hg ϖ hϖ μF hμF μ₀ μout μin hμ₀ hμout hμin Q I₀ Jout Jin hI₀ hJout hJin Jin'
  have hgi (i : Fin s) : projection σ (g i)⁻¹ = permutation (s + 1) F (simpleSwap i) := by
    rw [map_inv, hg i, ← map_inv]
    simp [simpleSwap, Equiv.swap_inv]
  exact ⟨kpExceptional_range_eq_iInf_ker hAdj hImg hϖ μF hμF P hP h₀ hg hμ₀ hμout hI₀ hJout,
    kpExceptional_ker_eq_iSup_range hAdj hWeyl hϖ μF hμF P hP h₀ hg hgi hμ₀ hμin hI₀ hJin⟩

end KernelImage

/-- Kazhdan–Patterson, Theorem I.2.9(c) and (d), from Lemma I.2.7, Theorem I.2.9(a), (b), (e)
and Theorem I.2.6. -/
theorem kpExceptionalKernel_of (hAdj : KPPrincipalBorelAdjunctionStatement.{u})
    (hImg : KPExceptionalImageStatement.{u})
    (hWeyl : KPNormalizedWeylIntertwiningStatement.{u}) : KPExceptionalKernelStatement.{u} := by
  intro F _ _ _ _ s n _ hζ hn H hH c hc ψ hψ hA σ D ε hσ
  exact kpExceptionalKernelAtCover_of_inputs hAdj
    (hImg F (s + 1) n hζ hn H hH c hc ψ hψ (Nat.succ_pos s) hσ)
    (hWeyl F s n hζ hn H hH c hc ψ hψ D ε hσ)

/-- Kazhdan–Patterson, Theorem I.2.9(c) and (d). -/
theorem kpExceptionalKernel : KPExceptionalKernelStatement.{u} :=
  kpExceptionalKernel_of kpPrincipalBorelAdjunction kpExceptionalImage kpNormalizedWeylIntertwining

end Langlands.KazhdanPatterson

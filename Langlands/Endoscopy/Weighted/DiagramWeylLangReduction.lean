import Langlands.Endoscopy.Weighted.DiagramWeylPeriodic
import Langlands.Endoscopy.Weighted.DiagramIntegralTransport
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof

/-! # The Weyl–Lang statement from integral transport and periodic representatives

The statement `DiagramWeylLangStatement` follows from
`DiagramIntegralTransportStatement` (an integral representative of the
prescribed Weyl action) and `DiagramWeylPeriodicStatement` (a torus correction
with periodic Frobenius defect), using the Lang equation for
`diagramFrobenius` on the unramified integral subgroup. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel IntermediateField

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison LocalGalois.Separable

universe u

namespace DiagramWeylLangReduction

open UnramifiedUnitLangProof

set_option maxHeartbeats 1000000 in
/-- **Lang equation for `diagramFrobenius`.** A point of the unramified integral
subgroup of a reductive model whose Frobenius defect is periodic is of the form
`(σ • b)⁻¹ * b` with `b` in the unramified integral subgroup, where
`σ = diagramFrobenius F`. -/
theorem exists_coboundary_of_periodicDefect {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G) (hM : IsReductive M.group)
    {a : G.affinePoints (CommAlgCat.of F (SeparableClosure F))} (ha : a ∈ unramifiedUnit M)
    (hpd : PeriodicDefect (diagramFrobenius F) a) :
    ∃ b ∈ unramifiedUnit M, (diagramFrobenius F • b)⁻¹ * b = a := by
  unfold diagramFrobenius at hpd ⊢
  obtain ⟨hφdense, hφres⟩ := (exists_fixedField_arithmeticFrobenius F).choose_spec
  generalize (exists_fixedField_arithmeticFrobenius F).choose = φ at hφdense hφres hpd ⊢
  set σ : SeparableClosure F ≃ₐ[F] SeparableClosure F := φ.liftNormal (SeparableClosure F)
    with hσ_def
  have hdense : ∀ E : IntermediateField F (SeparableClosure F), FiniteDimensional F E →
      E ≤ inertiaFixedField F → ∀ τ : SeparableClosure F ≃ₐ[F] SeparableClosure F,
        ∃ m : ℤ, ∀ e ∈ E, (σ ^ m) e = τ e :=
    fun E _ hE τ => exists_zpow_eq_on φ hφdense hE τ
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨n, hn, hPn⟩ := hpd
  change twistedProduct σ a n = 1 at hPn
  obtain ⟨E, hEfin, hEgal, hEN, haE⟩ := exists_finite_definedOver M ha
  obtain ⟨ζ, hζN, hζ⟩ := exists_root_frobenius φ hφres hn
  have : FiniteDimensional F F⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  have hK₀N : E ⊔ F⟮ζ⟯ ≤ inertiaFixedField F :=
    sup_le hEN (IntermediateField.adjoin_simple_le_iff.mpr hζN)
  obtain ⟨E', hE'fin, hE'gal, hK₀E', hE'N⟩ :=
    GaloisCocycle.exists_finiteDimensional_isGalois_between (inertiaFixedField F)
      (E ⊔ F⟮ζ⟯) hK₀N
  have hEE' : E ≤ E' := le_sup_left.trans hK₀E'
  have hζE' : ζ ∈ E' :=
    hK₀E' ((le_sup_right : F⟮ζ⟯ ≤ E ⊔ F⟮ζ⟯) (IntermediateField.mem_adjoin_simple_self F ζ))
  obtain ⟨a', ha'⟩ := exists_affinePointMap_eq_of_definedOver E' (fun c => hEE' (haE c))
  set inc := G.affinePointMap (CommAlgCat.ofHom E'.val) with hinc_def
  set s := σ.restrictNormal E' with hs_def
  have hinc : ∀ y, inc (s • y) = σ • inc y := fun y =>
    GaloisPoint.relativeExtend_conjugate F E' (SeparableClosure F) G σ y
  have hincinj : Function.Injective inc :=
    GaloisPoint.relativeExtend_injective F E' (SeparableClosure F) G
  have hPmap : ∀ k, inc (twistedProduct s a' k) = twistedProduct σ a k := fun k => by
    rw [map_twistedProduct inc hinc a' k, ha']
  have hP'n : twistedProduct s a' n = 1 := hincinj (by rw [hPmap, hPn, map_one])
  have hsn : ∀ l : ℕ, s ^ l = 1 → n ∣ l := by
    intro l hl
    refine hζ l ?_
    have h1 : s ^ l = (1 : SeparableClosure F ≃ₐ[F] SeparableClosure F).restrictNormal E' :=
      hl.trans (map_one (AlgEquiv.restrictNormalHom E')).symm
    exact pow_apply_eq_of_restrictNormal_pow_eq h1 ζ hζE'
  have hwd : ∀ {i j : ℕ}, s ^ i = s ^ j → twistedProduct s a' i = twistedProduct s a' j :=
    fun hij => twistedProduct_eq_of_pow_eq hP'n hsn hij
  -- the cyclic cocycle attached to `a` on the finite level
  have hgen : ∀ g : E' ≃ₐ[F] E', ∃ k : ℕ, s ^ k = g :=
    exists_pow_restrictNormal_eq hdense hE'N
  choose kk hkk using hgen
  let c : (E' ≃ₐ[F] E') → G.affinePoints (CommAlgCat.of F E') :=
    fun g => (twistedProduct s a' (kk g))⁻¹
  have hcoc : ∀ g h, c (g * h) = c g * GaloisPoint.conjugate F E' G g (c h) := by
    intro g h
    exact twistedProduct_cocycle hP'n hsn kk hkk g h
  have hσK : ∀ x ∈ unramifiedUnit M, σ • x ∈ unramifiedUnit M :=
    fun x hx => smul_mem_unramifiedUnit M σ hx
  have hmemK : ∀ y : G.affinePoints (CommAlgCat.of F E'), M.HasIntegralCoordinates E' y →
      inc y ∈ unramifiedUnit M := fun y hy =>
    (mem_unramifiedUnit_iff M _).mpr
      ⟨(hasIntegralCoordinates_affinePointMap_iff M E' y).mpr hy,
        fun c => hE'N (definedOver_affinePointMap E' y c)⟩
  have hint : ∀ g, M.HasIntegralCoordinates E' (c g) := by
    intro g
    apply (hasIntegralCoordinates_affinePointMap_iff M E' _).mp
    have hcg : inc (c g) ∈ unramifiedUnit M := by
      change inc (twistedProduct s a' (kk g))⁻¹ ∈ _
      rw [map_inv, hPmap]
      exact inv_mem (twistedProduct_mem _ hσK ha _)
    exact ((mem_unramifiedUnit_iff M _).mp hcg).1
  -- the integral cocycle is a coboundary (KP Lemma 8.1.4)
  obtain ⟨f, hfint, hcob⟩ := localUnramifiedIntegralCocycleVanishing F G M hM.smooth
    (connectedSpace_specialFibre M hM) E' hE'N c hcoc hint
  refine ⟨inc f⁻¹, ?_, ?_⟩
  · rw [map_inv]
    exact inv_mem (hmemK f hfint)
  · have hks : twistedProduct s a' (kk s) = a' :=
      (hwd ((hkk s).trans (pow_one s).symm)).trans (twistedProduct_one s a')
    have hcs : a'⁻¹ = f * (s • f)⁻¹ := by
      have h := hcob s
      change (twistedProduct s a' (kk s))⁻¹ = _ at h
      rw [hks] at h
      exact h
    have ha'eq : a' = (s • f) * f⁻¹ := by
      rw [← inv_inv a', hcs, mul_inv_rev, inv_inv]
    rw [← ha', ha'eq, map_mul, hinc, map_inv, smul_inv', inv_inv]

end DiagramWeylLangReduction

open DiagramWeylLangReduction in
/-- **Reduction of the Weyl–Lang statement.** Integral transport between maximal
tori and periodic representatives of integral Weyl actions imply
`DiagramWeylLangStatement`. -/
theorem diagramWeylLang_of_periodic (htr : DiagramIntegralTransportStatement.{u})
    (hpd : DiagramWeylPeriodicStatement.{u}) : DiagramWeylLangStatement.{u} := by
  intro F _ _ _ _ _ σ A H hH M hM T t ht Q hQ U x hx
  obtain ⟨D, C, d, π, hcov⟩ := Langlands.GroupScheme.simplyConnectedDerivedCoverExistence F H hH
  obtain ⟨L, -, -, -, hLun, htrans⟩ := htr d π hcov M hM
  obtain ⟨e, -⟩ := hQ.2.1
  obtain ⟨-, hconj⟩ := htrans T T t t ht ht Q Q hQ.1 ⟨e⟩ hQ.1 ⟨e⟩
  obtain ⟨h, hh, hhx⟩ := hconj x hx
  set j := C.affinePointsTarget (π ≫ d) A with hj_def
  have hnM : j h ∈ unramifiedUnit M := by
    rw [hLun] at hh
    exact Subgroup.mem_comap.mp (Subgroup.mem_inf.mp hh).1
  have hagree : ∀ a ∈ U, MulAut.conj (j h) a = MulAut.conj x a := fun a ha => by
    simpa only [MulAut.conj_apply] using hhx a ha
  have hnU : U.map (MulAut.conj (j h)).toMonoidHom = U := by
    refine Eq.trans ?_ hx
    ext y
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, (hagree a ha).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, hagree a ha⟩
  obtain ⟨c, hcM, hcper, hcn⟩ := hpd F H hH M hM T t ht Q hQ (j h) hnM hnU
  obtain ⟨b, hb, hba⟩ := exists_coboundary_of_periodicDefect hH M hM (inv_mem hcM) hcper
  refine ⟨b⁻¹, inv_mem hb, fun a ha => ?_⟩
  have hg : b⁻¹ * (σ • b⁻¹)⁻¹ = c := by
    rw [smul_inv', inv_inv, ← inv_inv c, ← hba, mul_inv_rev, inv_inv]
  rw [hg, hcn a ha, hagree a ha]

end Langlands.Endoscopy.Weighted

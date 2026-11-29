import Langlands.BaseChange.TwistedCharacter.FiniteTwistInterpolation
import Langlands.BaseChange.TwistedCharacter.EquivariantLine
import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Twist.SubquotientProof

/-! # Interpolation of twisted traces in a compact open corner -/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis HarishChandraSchwartz MeasureTheory Hecke

universe uG uL uI z

section FiniteFamily

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (θ : G ≃* G) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

include hK in
/-- A finite family of visible twisted traces admits simultaneous interpolation of any
linear functional on distributions, with the test in the fixed corner. -/
private theorem exists_corner_test_on_finite_family (hθK : ∀ k ∈ K, θ.symm k ∈ K)
    {I : Type uI} [Finite I] {V : I → Type z} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ G (V i)) (hπ : ∀ i, IsAdmissible (π i))
    (hirr : ∀ i, (π i).IsIrreducible) (hfix : ∀ i, fixedVectors (π i) K.toSubgroup ≠ ⊥)
    (A : ∀ i, (π i).Equiv ((π i).comp θ.toMonoidHom))
    (Φ : Module.Dual ℂ (Distribution G)) :
    ∃ f : TestFunction.biInvariant K.toSubgroup K.toSubgroup,
      ∀ i, twistedDistribution μ (π i) (hπ i) (A i).toLinearMap f =
        Φ (twistedDistribution μ (π i) (hπ i) (A i).toLinearMap) := by
  classical
  let S : Setoid I :=
    { r := fun i j => Nonempty ((π i).Equiv (π j))
      iseqv := ⟨fun i => ⟨Representation.Equiv.refl (π i)⟩,
        fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩ }
  let Q := Quotient S
  let : Fintype Q := Fintype.ofFinite Q
  let d (i : I) := twistedDistribution μ (π i) (hπ i) (A i).toLinearMap
  have hne : Pairwise (fun q r : Q => ¬ Nonempty ((π q.out).Equiv (π r.out))) := by
    intro q r hqr he
    exact hqr ((Quotient.out_eq q).symm.trans
      ((Quotient.sound (s := S) he).trans (Quotient.out_eq r)))
  obtain ⟨f, hf⟩ := exists_twistedDistribution_corner_values μ θ K hK hθK
    (fun q : Q => π q.out) (fun q => hπ q.out) (fun q => hirr q.out) hne
    (fun q => hfix q.out) (fun q => (A q.out).toLinearMap)
    (fun q g => (A q.out).isIntertwining' g) (fun q => (A q.out).injective)
    (fun q => Φ (d q.out))
  refine ⟨HeckeAlgebra.Corner.toBiInvariant μ K hK f, fun i => ?_⟩
  let q : Q := Quotient.mk S i
  obtain ⟨e⟩ : S.r q.out i := Quotient.exact (Quotient.out_eq q)
  obtain ⟨b, hb⟩ := exists_twistedDistribution_eq_smul_of_equiv μ θ
    (hπ q.out) (hirr q.out) (hπ i) e (A q.out) (A i)
  have hq : d q.out (HeckeAlgebra.Corner.toBiInvariant μ K hK f) = Φ (d q.out) := hf q
  change d i _ = Φ (d i)
  change d i = b • d q.out at hb
  rw [hb, LinearMap.smul_apply, hq, map_smul]

end FiniteFamily

section Projection

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

private def cornerProject :
    SchwartzBruhat G →ₗ[ℂ] TestFunction.biInvariant K.toSubgroup K.toSubgroup :=
  (HeckeAlgebra.Corner.toBiInvariant μ K hK).toLinearMap.comp
    ((HeckeAlgebra.Corner.project μ K hK).comp (HeckeAlgebra.toTestFunction μ).symm.toLinearMap)

private theorem cornerProject_corner
    (f : TestFunction.biInvariant K.toSubgroup K.toSubgroup) :
    cornerProject μ K hK f = f :=
  congrArg (HeckeAlgebra.Corner.toBiInvariant μ K hK)
    (HeckeAlgebra.Corner.project_toHeckeAlgebra μ K hK
      ((HeckeAlgebra.Corner.toBiInvariant μ K hK).symm f))

local notation "eK" => HeckeAlgebra.toTestFunction μ (HeckeAlgebra.normalizedIndicator μ K hK)

private def cornerAverage : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat G :=
  (TestFunction.biInvariant K.toSubgroup K.toSubgroup).subtype.comp (cornerProject μ K hK)

local notation "P" => cornerAverage μ K hK

omit [BorelSpace G] [μ.IsHaarMeasure] in
private theorem characterMultiplyTest_convolution (ψ : G →* ℂˣ)
    (hψ : IsOpen (ψ.ker : Set G)) (f g : SchwartzBruhat G) :
    characterMultiplyTest ψ hψ (TestFunction.convolution μ f g) =
      TestFunction.convolution μ (characterMultiplyTest ψ hψ f)
        (characterMultiplyTest ψ hψ g) := by
  apply Hecke.TestFunction.ext
  intro x
  simp only [characterMultiplyTest_apply, TestFunction.convolution_apply]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [mul_mul_mul_comm, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]

private theorem cornerProject_characterMultiplyTest (ψ : G →* ℂˣ)
    (hψ : IsOpen (ψ.ker : Set G)) (hKψ : K.toSubgroup ≤ ψ.ker) (f : SchwartzBruhat G) :
    P (characterMultiplyTest ψ hψ f) = characterMultiplyTest ψ hψ (P f) := by
  have he : characterMultiplyTest ψ hψ eK = eK := by
    apply Hecke.TestFunction.ext
    intro x
    rw [characterMultiplyTest_apply]
    by_cases hx : x ∈ K
    · rw [MonoidHom.mem_ker.mp (hKψ hx), Units.val_one, one_mul]
    · have hz : eK x = 0 := by
        change HeckeAlgebra.normalizedIndicator μ K hK x = 0
        rw [HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hx, mul_zero]
      rw [hz, mul_zero]
  change TestFunction.convolution μ (TestFunction.convolution μ eK
    (characterMultiplyTest ψ hψ f)) eK =
    characterMultiplyTest ψ hψ (TestFunction.convolution μ (TestFunction.convolution μ eK f) eK)
  simp only [characterMultiplyTest_convolution, he]

private theorem cornerProject_leftTests (a : Subgroup.center G) (f : SchwartzBruhat G) :
    P (GroupAction.leftTests (a : G) f) = GroupAction.leftTests (a : G) (P f) := by
  have h (t : SchwartzBruhat G) :
      TestFunction.leftTranslate (a : G) t = TestFunction.rightTranslate ((a : G)⁻¹) t := by
    apply Hecke.TestFunction.ext
    intro x
    exact congrArg t ((Subgroup.mem_center_iff.mp (a⁻¹).property x).symm)
  change TestFunction.convolution μ (TestFunction.convolution μ eK
    (TestFunction.leftTranslate (a : G) f)) eK =
    TestFunction.leftTranslate (a : G)
      (TestFunction.convolution μ (TestFunction.convolution μ eK f) eK)
  rw [h f, TestFunction.convolution_rightTranslate,
    ← h (TestFunction.convolution μ eK f), TestFunction.convolution_leftTranslate]

end Projection

section Transfer

/-- Simultaneous evaluation on each finite subfamily in the image of a projection
allows transport of any linear form through precomposition with that projection. -/
private theorem exists_functional_on_projected_duals
    {V J : Type*} [AddCommGroup V] [Module ℂ V]
    (p : V →ₗ[ℂ] V) (d : J → Module.Dual ℂ V)
    (hfinite : ∀ (s : Finset J) (f : V), ∃ a : V, p a = a ∧ ∀ i ∈ s, d i a = d i f)
    (Φ : Module.Dual ℂ (Module.Dual ℂ V)) :
    ∃ Ψ : Module.Dual ℂ (Module.Dual ℂ V), ∀ i, Ψ ((d i).comp p) = Φ (d i) := by
  let S := Submodule.span ℂ (Set.range d)
  let r := (LinearMap.lcomp ℂ ℂ p).domRestrict S
  have hr : LinearMap.ker r = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    apply Subtype.ext
    ext f
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp y.property
    obtain ⟨a, ha, hval⟩ := hfinite c.support f
    have hmatch : (y : Module.Dual ℂ V) a = (y : Module.Dual ℂ V) f := by
      rw [← hc]
      simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_congr rfl fun i hi => congrArg (c i • ·) (hval i hi)
    have hz := LinearMap.congr_fun hy a
    change y.val (p a) = 0 at hz
    change y.val f = 0
    simpa only [ha, hmatch] using hz
  obtain ⟨l, hl⟩ := r.exists_leftInverse_of_injective hr
  refine ⟨Φ.comp (S.subtype.comp l), fun i => ?_⟩
  let x : S := ⟨d i, Submodule.subset_span (Set.mem_range_self i)⟩
  exact congrArg (fun y : S => Φ y.val) (LinearMap.congr_fun hl x)

end Transfer

section CentralNormalization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : Type*} [CommGroup L] (p : G →* L) (hp : IsLocallyConstant p)

include hp in
omit [IsTopologicalGroup G] in
private theorem open_ker_comp_degree (χ : L →* ℂˣ) :
    IsOpen ((χ.comp p).ker : Set G) :=
  (hp.comp χ).isOpen_fiber 1

local notation "M[" χ "]" =>
  characterMultiplyTest (MonoidHom.comp χ p) (open_ker_comp_degree p hp χ)
local notation "D[" χ "]" =>
  characterTwistDistribution (MonoidHom.comp χ p) (open_ker_comp_degree p hp χ)

private theorem degreeTwist_mul (χ η : L →* ℂˣ) (d : Distribution G) :
    D[χ] (D[η] d) = D[χ * η] d := by
  ext f
  change d (M[η] (M[χ] f)) = d (M[χ * η] f)
  apply congrArg (d : SchwartzBruhat G → ℂ)
  apply Hecke.TestFunction.ext
  intro g
  simp only [characterMultiplyTest_apply, MonoidHom.comp_apply, MonoidHom.mul_apply, Units.val_mul]
  rw [← mul_assoc, mul_comm (η (p g) : ℂ)]

private theorem characterMultiplyTest_leftTests (χ : L →* ℂˣ) (g : G)
    (f : SchwartzBruhat G) :
    M[χ] (GroupAction.leftTests g f) = (χ (p g) : ℂ) • GroupAction.leftTests g (M[χ] f) := by
  apply Hecke.TestFunction.ext
  intro x
  change (χ (p x) : ℂ) * f (g⁻¹ * x) =
    (χ (p g) : ℂ) * ((χ (p (g⁻¹ * x)) : ℂ) * f (g⁻¹ * x))
  rw [← mul_assoc, ← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel_left]

private theorem finiteTwistFamilyInterpolation_of_centralCharacters
    {A : Type*} [CommGroup A] (c : A →* Subgroup.center G)
    (hc : Function.Injective (p.comp ((Subgroup.center G).subtype.comp c)))
    (hF : Finite (L ⧸ (((Subgroup.center G).subtype.comp c).range.map p)))
    (hSep : Function.Injective (twistParameterEvaluation (L := L)))
    {I : Type uI} [Finite I] (d : I → Distribution G) (ω : I → A →* ℂˣ)
    (hω : ∀ i a f, d i (GroupAction.leftTests (c a : G) f) = (ω i a : ℂ) * d i f)
    (Φ : Module.Dual ℂ (Distribution G)) (P : I → L →₀ ℂ)
    (hP : ∀ i χ, Φ (D[χ] (d i)) = finsuppCharacterSum (P i) χ) :
    ∃ f : SchwartzBruhat G, ∀ i χ, D[χ] (d i) f = Φ (D[χ] (d i)) := by
  classical
  let C := ((Subgroup.center G).subtype.comp c).range
  have hext (i : I) : ∃ η : L →* ℂˣ, η.comp (p.comp ((Subgroup.center G).subtype.comp c)) =
      (ω i)⁻¹ :=
    Topology.exists_complex_character_extension _ hc (ω i)⁻¹
  choose η hη using hext
  let d' (i : I) := D[η i] (d i)
  have hC (i : I) (g : G) (hg : g ∈ C) (f : SchwartzBruhat G) :
      d' i (GroupAction.leftTests g f) = d' i f := by
    obtain ⟨a, ha⟩ := hg
    change (c a : G) = g at ha
    subst g
    have he := DFunLike.congr_fun (hη i) a
    change η i (p (c a : G)) = (ω i a)⁻¹ at he
    change d i (M[η i] (GroupAction.leftTests (c a : G) f)) = d i (M[η i] f)
    rw [characterMultiplyTest_leftTests p hp, map_smul, smul_eq_mul, hω, he,
      ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  let Q (i : I) := Finsupp.onFinset (P i).support (fun a => P i a * (η i a : ℂ))
    (fun a ha => Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul ha))
  have hQ (i : I) : (Q i).support = (P i).support := by
    ext a
    simp [Q, Finsupp.mem_support_iff, Units.ne_zero]
  have hP' (i : I) (χ : L →* ℂˣ) : Φ (D[χ] (d' i)) = finsuppCharacterSum (Q i) χ := by
    rw [show d' i = D[η i] (d i) from rfl, degreeTwist_mul p hp, hP]
    simp only [finsuppCharacterSum, Finsupp.sum, hQ, Q, Finsupp.onFinset_apply,
      MonoidHom.mul_apply, Units.val_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  obtain ⟨f, hf⟩ := finiteTwistFamilyInterpolation p hp C hF hSep I d' Φ Q hC hP'
  refine ⟨f, fun i χ => ?_⟩
  have he' : (χ * (η i)⁻¹) * η i = χ := by
    apply MonoidHom.ext
    intro a
    change χ a * (η i a)⁻¹ * η i a = χ a
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hback : D[χ * (η i)⁻¹] (d' i) = D[χ] (d i) :=
    (degreeTwist_mul p hp (χ * (η i)⁻¹) (η i) (d i)).trans
      (congrArg (fun ψ => D[ψ] (d i)) he')
  simpa only [hback] using hf i (χ * (η i)⁻¹)

end CentralNormalization

section Interpolation

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (θ : G ≃* G) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  {L : Type uL} [CommGroup L] (p : G →* L) (hp : IsLocallyConstant p)

local notation "D[" χ "]" =>
  characterTwistDistribution (MonoidHom.comp χ p) (open_ker_comp_degree p hp χ)

include hK in
/-- A regular form on the character twists of finitely many visible irreducible
pairs is evaluation at one test in the compact open corner. The central lattice
normalizes the traces before applying finite twist interpolation. -/
theorem finiteTwistCornerInterpolation (hθK : ∀ k ∈ K, θ.symm k ∈ K)
    (hpθ : ∀ g, p (θ g) = p g) (hKp : K.toSubgroup ≤ p.ker)
    {Z : Type*} [CommGroup Z] (c : Z →* Subgroup.center G)
    (hc : Function.Injective (p.comp ((Subgroup.center G).subtype.comp c)))
    (hF : Finite (L ⧸ ((Subgroup.center G).subtype.comp c).range.map p))
    (hSep : Function.Injective (twistParameterEvaluation (L := L)))
    {I : Type uI} [Finite I] {V : I → Type z}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ G (V i)) (hπ : ∀ i, IsAdmissible (π i))
    (hirr : ∀ i, (π i).IsIrreducible) (hfix : ∀ i, fixedVectors (π i) K.toSubgroup ≠ ⊥)
    (A : ∀ i, (π i).Equiv ((π i).comp θ.toMonoidHom)) (ω : I → Z →* ℂˣ)
    (hω : ∀ i a f, twistedDistribution μ (π i) (hπ i) (A i).toLinearMap
          (GroupAction.leftTests (c a : G) f) =
        (ω i a : ℂ) * twistedDistribution μ (π i) (hπ i) (A i).toLinearMap f)
    (Φ : Module.Dual ℂ (Distribution G)) (coeff : I → L →₀ ℂ)
    (hcoeff : ∀ i χ, Φ (D[χ] (twistedDistribution μ (π i) (hπ i) (A i).toLinearMap)) =
      finsuppCharacterSum (coeff i) χ) :
    ∃ f : TestFunction.biInvariant K.toSubgroup K.toSubgroup,
      ∀ i χ, D[χ] (twistedDistribution μ (π i) (hπ i) (A i).toLinearMap) f =
        Φ (D[χ] (twistedDistribution μ (π i) (hπ i) (A i).toLinearMap)) := by
  classical
  let r := cornerAverage μ K hK
  let d (i : I) := twistedDistribution μ (π i) (hπ i) (A i).toLinearMap
  let J := I × (L →* ℂˣ)
  let t (j : J) := D[j.2] (d j.1)
  have htrivial (χ : L →* ℂˣ) : K.toSubgroup ≤ (χ.comp p).ker := by
    intro g hg
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp (hKp hg), map_one]
  have hfinite (s : Finset J) (f : SchwartzBruhat G) :
      ∃ a : SchwartzBruhat G, r a = a ∧ ∀ j ∈ s, t j a = t j f := by
    let S := {j : J // j ∈ s}
    let π' (j : S) := twist (j.val.2.comp p) (π j.val.1)
    have hπ' (j : S) : IsAdmissible (π' j) :=
      (isAdmissible_twist_iff (j.val.2.comp p) (π j.val.1)
        (open_ker_comp_degree p hp j.val.2)).mpr (hπ j.val.1)
    have hirr' (j : S) : (π' j).IsIrreducible :=
      (isIrreducible_twist_iff (j.val.2.comp p) (π j.val.1)).mpr (hirr j.val.1)
    have hfix' (j : S) : fixedVectors (π' j) K.toSubgroup ≠ ⊥ := by
      change fixedVectors (twist (j.val.2.comp p) (π j.val.1)) K.toSubgroup ≠ ⊥
      rw [fixedVectors_twist_eq_of_le_ker _ _ _ (htrivial j.val.2)]
      exact hfix j.val.1
    let A' (j : S) : (π' j).Equiv ((π' j).comp θ.toMonoidHom) :=
      twistTwistedIntertwiner θ (j.val.2.comp p) (fun g => congrArg j.val.2 (hpθ g)) (A j.val.1)
    have hd (j : S) : twistedDistribution μ (π' j) (hπ' j) (A' j).toLinearMap = t j.val :=
      twistedDistribution_twist_eq_comp μ (π j.val.1) (hπ j.val.1) (A j.val.1).toLinearMap
        (j.val.2.comp p) (open_ker_comp_degree p hp j.val.2) (hπ' j)
    obtain ⟨a, ha⟩ := exists_corner_test_on_finite_family μ θ K hK hθK
      π' hπ' hirr' hfix' A' (Module.Dual.eval ℂ (SchwartzBruhat G) f)
    refine ⟨a, congrArg Subtype.val (cornerProject_corner μ K hK a), fun j hj => ?_⟩
    have he := ha (⟨j, hj⟩ : S)
    rw [hd] at he
    exact he
  obtain ⟨Ψ, hΨ⟩ := exists_functional_on_projected_duals r t hfinite Φ
  let d' (i : I) := (d i).comp r
  have hcommute (i : I) (χ : L →* ℂˣ) : (D[χ] (d i)).comp r = D[χ] (d' i) := by
    apply LinearMap.ext
    intro f
    change d i (characterMultiplyTest (χ.comp p) _ (r f)) =
      d i (r (characterMultiplyTest (χ.comp p) _ f))
    rw [cornerProject_characterMultiplyTest μ K hK _ _ (htrivial χ)]
  have hω' (i : I) (a : Z) (f : SchwartzBruhat G) :
      d' i (GroupAction.leftTests (c a : G) f) = (ω i a : ℂ) * d' i f := by
    change d i (r (GroupAction.leftTests (c a : G) f)) = (ω i a : ℂ) * d i (r f)
    rw [cornerProject_leftTests μ K hK, hω]
  have hcoeff' (i : I) (χ : L →* ℂˣ) : Ψ (D[χ] (d' i)) = finsuppCharacterSum (coeff i) χ := by
    rw [← hcommute, hΨ (i, χ)]
    exact hcoeff i χ
  obtain ⟨f, hf⟩ := finiteTwistFamilyInterpolation_of_centralCharacters
    p hp c hc hF hSep d' ω hω' Ψ coeff hcoeff'
  refine ⟨cornerProject μ K hK f, fun i χ => ?_⟩
  change ((D[χ] (d i)).comp r) f = Φ (D[χ] (d i))
  rw [hcommute, hf i χ, ← hcommute]
  exact hΨ (i, χ)

end Interpolation

end Langlands.BaseChange

import Langlands.BaseChange.UnitsAffineHaar
import Langlands.BaseChange.TwistedCharacter.MatrixHaarChart
import Langlands.Shimura.Unitary.HarrisClozelLocalTrace.Growth

/-!
# Additive volumes and disjoint sets of integral matrices
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open MeasureTheory MeasureTheory.Measure _root_.Topology Set
open scoped NNReal ENNReal

variable {R : Type} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
  [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R]
  (ν : Measure R) [ν.IsAddHaarMeasure]

def scale (e : R ≃ₜ+ R) : ℝ := addHaarScalarFactor (ν.map e.symm) ν

omit [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] in
theorem scale_pos (e : R ≃ₜ+ R) : 0 < scale ν e := by
  have : (ν.map e.symm).IsAddHaarMeasure := e.symm.isAddHaarMeasure_map ν
  exact_mod_cast addHaarScalarFactor_pos_of_isAddHaarMeasure (ν.map e.symm) ν

theorem volume_image (e : R ≃ₜ+ R) {S : Set R} (hS : IsCompact S) :
    ν.real (e '' S) = scale ν e * ν.real S := by
  have : (ν.map e.symm).IsAddHaarMeasure := e.symm.isAddHaarMeasure_map ν
  have he : e '' S = e.symm ⁻¹' S := by
    ext x
    exact ⟨by rintro ⟨y,h,rfl⟩; simpa,fun h => ⟨e.symm x,h,e.apply_symm_apply _⟩⟩
  rw [measureReal_def,he,← Measure.map_apply (show Measurable e.symm from e.symm.continuous.measurable) hS.measurableSet,
    isAddLeftInvariant_eq_smul (ν.map e.symm) ν, Measure.smul_apply]
  change ((addHaarScalarFactor (ν.map e.symm) ν : ℝ≥0∞) * ν S).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]; rfl

omit [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] in
lemma volume_add (a : R) (S : Set R) : ν.real ((a + ·) '' S) = ν.real S := by
  have he : (a + ·) '' S = (-a + ·) ⁻¹' S := by
    ext x
    exact ⟨by rintro ⟨y,h,rfl⟩; simpa,fun h => ⟨-a+x,h,add_neg_cancel_left _ _⟩⟩
  rw [measureReal_def,he,measure_preimage_add,measureReal_def]

section
omit [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]

def rightAut (u : Rˣ) : R ≃ₜ+ R where
  toAddEquiv := AddAut.mulRight u
  continuous_toFun := continuous_id.mul continuous_const
  continuous_invFun := continuous_id.mul continuous_const

def leftAut (u : Rˣ) : R ≃ₜ+ R where
  toAddEquiv := Multiplicative.toAdd (AddAut.mulLeft u)
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id
end

theorem volume_right (hval : IsOpenEmbedding (Units.val : Rˣ → R))
    (K : OpenSubgroup Rˣ) (hK : IsCompact (K : Set Rˣ)) {u : Rˣ} (hu : u ∈ K)
    {S : Set R} (hS : IsCompact S) : ν.real ((· * u.val) '' S) = ν.real S := by
  let C := Units.val '' (K : Set Rˣ)
  have hc : IsCompact C := hK.image hval.continuous
  have ho : IsOpen C := hval.isOpenMap _ K.isOpen
  have he : rightAut u '' C = C := by
    ext x
    constructor
    · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨g*u,K.mul_mem hg hu,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨_,⟨g*u⁻¹,K.mul_mem hg (K.inv_mem hu),rfl⟩,
        congrArg Units.val (inv_mul_cancel_right g u)⟩
  have hp : 0 < ν.real C := ENNReal.toReal_pos
    (ho.measure_pos ν ⟨_,⟨1,K.one_mem,rfl⟩⟩).ne' hc.measure_ne_top
  have hm := volume_image ν (rightAut u) hc
  rw [he] at hm
  have h1 : scale ν (rightAut u) = 1 := mul_right_cancel₀ hp.ne' (hm.symm.trans (one_mul _).symm)
  exact (volume_image ν (rightAut u) hS).trans (by rw [h1,one_mul])

variable [MeasurableSpace Rˣ] [BorelSpace Rˣ] (μ : Measure Rˣ) [μ.IsHaarMeasure]
  (hval : IsOpenEmbedding (Units.val : Rˣ → R)) (K : OpenSubgroup Rˣ) (hK : IsCompact (K : Set Rˣ))

include hval hK in
theorem chart_subgroup : ∃ c : ℝ, 0 ≤ c ∧ ∀ S : Set Rˣ, IsCompact S → S ⊆ K →
    μ.real S ≤ c * ν.real (Units.val '' S) := by
  obtain ⟨c,hc,he⟩ := BaseChange.unitsAffineHaar R hval K hK μ ν
  refine ⟨c,by positivity,?_⟩
  intro S hS hs
  let f := fun u : Rˣ => u.val - 1
  have hf : Function.Injective f := fun x y h => Units.ext (sub_left_inj.mp h)
  have hm := (hS.image (show Continuous f from hval.continuous.sub continuous_const)).measurableSet
  have eq := congrArg (fun m : Measure R => m (f '' S)) he
  change ((μ.restrict (K : Set Rˣ)).map f) (f '' S) = _ at eq
  rw [Measure.map_apply (show Measurable f from (hval.continuous.sub continuous_const).measurable) hm,
    Set.preimage_image_eq _ hf, Measure.restrict_apply hS.measurableSet,inter_eq_left.mpr hs,
    Measure.smul_apply,Measure.restrict_apply hm,inter_eq_left.mpr (by
      rintro _ ⟨x,hx,rfl⟩; exact ⟨⟨x,hs hx⟩,rfl⟩)] at eq
  change μ S = (c : ℝ≥0∞) * ν (f '' S) at eq
  have ht : f '' S = (-1 + ·) '' (Units.val '' S) := by
    rw [Set.image_image]; simp only [f,sub_eq_add_neg,add_comm]
  rw [measureReal_def,eq,ENNReal.toReal_mul,ENNReal.coe_toReal, ← measureReal_def,ht,volume_add]

include hval hK in
theorem chart_compact {C : Set Rˣ} (hC : IsCompact C) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ S : Set Rˣ, IsCompact S → S ⊆ C →
      μ.real S ≤ c * ν.real (Units.val '' S) := by
  obtain ⟨c,hc,he⟩ := chart_subgroup ν μ hval K hK
  let U := fun g : Rˣ => (g⁻¹ * ·) ⁻¹' (K : Set Rˣ)
  obtain ⟨t,ht⟩ := hC.elim_finite_subcover U (fun g => K.isOpen.preimage (continuous_const.mul continuous_id))
    (fun g _ => mem_iUnion.mpr ⟨g,by simp [U]⟩)
  refine ⟨∑ g ∈ t, c * scale ν (leftAut g⁻¹),Finset.sum_nonneg fun _ _ =>
    mul_nonneg hc (scale_pos ν _).le,?_⟩
  intro S hS hs
  have heq : S = ⋃ g ∈ t, S ∩ U g := by rw [← inter_iUnion₂, inter_eq_left.mpr (hs.trans ht)]
  conv_lhs => rw [heq]
  refine (measureReal_biUnion_finset_le t _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ => ?_
  let T := S ∩ U g
  have ht' : IsCompact T := hS.inter_right (K.isClosed.preimage (continuous_const.mul continuous_id))
  have ht'' : IsCompact ((g⁻¹ * ·) '' T) := ht'.image (continuous_const.mul continuous_id)
  have hi := he _ ht'' (by rintro _ ⟨x,hx,rfl⟩; exact hx.2)
  have hpre : (g⁻¹ * ·) '' T = (g * ·) ⁻¹' T := by
    ext x
    exact ⟨by rintro ⟨y,h,rfl⟩; simpa,fun h => ⟨g*x,h,inv_mul_cancel_left _ _⟩⟩
  have he' : Units.val '' ((g⁻¹ * ·) '' T) = leftAut g⁻¹ '' (Units.val '' T) := by
    rw [Set.image_image,Set.image_image]; rfl
  rw [he', volume_image ν _ (ht'.image hval.continuous), hpre, measureReal_def,
    measure_preimage_mul, ← measureReal_def,← mul_assoc] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left (measureReal_mono (image_mono inter_subset_left)
    (hS.image hval.continuous).measure_ne_top) (mul_nonneg hc (scale_pos ν _).le))

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel HarishChandraSchwartz

variable {E : Type} [Field E] [ValuativeRel E] {π : Eˣ} (hp : IsUniformizingElement (valuation E) π)
  {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) E

include hp in
lemma near_one {M : Mat} (h : Level (valuation E) π 1 M) :
    ∃ k ∈ integral E n, k.val = 1 + M := by
  have he (i j) := (level_iff hp 1 (M i j)).mpr (h i j)
  choose a ha ha' using he
  let A := Matrix.of a
  let f := (valuation E).integer.subtype
  have he' : f.mapMatrix A = M := by ext i j; exact ha' i j
  have hunit : IsUnit (1+A) := by
    rw [Matrix.isUnit_iff_isUnit_det,← IsLocalRing.residue_ne_zero_iff_isUnit,RingHom.map_det,
      map_add,map_one]
    have he'' : (IsLocalRing.residue _).mapMatrix A = 0 := by
      ext i j
      change IsLocalRing.residue _ (a i j) = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      simpa using ha i j
    rw [he'',add_zero,Matrix.det_one]
    exact one_ne_zero
  refine ⟨_,⟨hunit.unit,rfl⟩,?_⟩
  change f.mapMatrix (1+A) = 1+M
  rw [map_add,map_one,he']

variable {hp}
lemma Level.smul {M : Mat} {r s : ℤ} {z : E} (h : Level (valuation E) π r M)
    (hz : valuation E z ≤ valuation E (π : E)^s) : Level (valuation E) π (s+r) (z • M) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, zpow_add₀ (valuation_pos _ π).ne']
  exact mul_le_mul' hz (h i j)

lemma Level.both {u v : GeneralLinear n E} (hu : u ∈ integral E n) (hv : v ∈ integral E n)
    {M : Mat} {r : ℤ} (h : Level (valuation E) π r M) :
    Level (valuation E) π r (u.val * M * v.val) := by
  simpa only [zero_add,add_zero] using ((level_zero_integral hu).mul h).mul (level_zero_integral hv)

variable (hp)
def axis (x : Vertex hp n) := (coord_spec hp (rep x)).choose
lemma axis_mem (x : Vertex hp n) : axis hp x ∈ integral E n :=
  (coord_spec hp (rep x)).choose_spec.1
lemma axis_eq (x : Vertex hp n) : ∃ l ∈ integral E n,
    rep x = axis hp x * torus π (coord hp (rep x)) * l :=
  (coord_spec hp (rep x)).choose_spec.2

/-- The packet with index x consists of k in K sending the diagonal lattice to x. -/
def packet (x : Vertex hp n) (a : Fin n → ℤ) :=
  {M : Mat | ∃ u ∈ integral E n, u.val = M ∧ vertex hp (u * torus π a) = x}

lemma packet_mem {x : Vertex hp n} {a : Fin n → ℤ} (hx : coord hp (rep x) = a)
    {M : Mat} (h1 : Level (valuation E) π 1 M)
    (h2 : Level (valuation E) π 1 ((torus π a)⁻¹.val * M * (torus π a).val)) :
    (axis hp x).val * (1+M) ∈ packet hp x a := by
  obtain ⟨u,hu,heu⟩ := near_one hp h1
  obtain ⟨v,hv,hev⟩ := near_one hp h2
  obtain ⟨l,hl,he⟩ := axis_eq hp x
  rw [hx] at he
  have hv' : (torus π a)⁻¹ * u * torus π a = v := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,heu,hev,mul_add,mul_one,add_mul,Units.inv_mul]
  refine ⟨axis hp x * u,mul_mem (axis_mem hp x) hu,by rw [Units.val_mul,heu],?_⟩
  have he' := vertex_rep x
  rw [he,vertex_right hp _ hl] at he'
  rw [show axis hp x * u * torus π a = axis hp x * torus π a * v by rw [← hv']; group,
    vertex_right hp _ hv,he']

variable {k : Type} [Field k] [Algebra k E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [TopologicalSpace k] [IsModuleTopology k E] (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x)

lemma diagonal_diff {x g : GeneralLinear n E} {R m : ℤ} (hR : 0 ≤ R) (hm : 0 ≤ m)
    (hg : Bounded hp R g) (ht : Bounded hp m (x⁻¹ * g * theta c hc n x)) (i : Fin n) :
    |coord hp x i + coord hp x i.rev| ≤ 2*n*R + 2*n*m := by
  have he := abs_le.mp (hg.left hR (theta c hc n x) i)
  have he' := abs_le.mp (ht.right hm x i)
  rw [theta_coord,Pi.neg_apply,Function.comp_apply,Fin.revPerm_apply] at he
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul] at he'
  rw [abs_le]; omega

include hp in
lemma t_level {a : Fin n → ℤ} {s : ℤ} (ha : ∀ i, |a i + a i.rev| ≤ s) :
    Level (valuation E) π (-s) (((theta c hc n (torus π a))⁻¹ * torus π a).val) := by
  obtain ⟨D,hD,he⟩ := theta_torus (π := π) c hc a
  rw [he,mul_inv_rev,tneg,inv_inv,mul_assoc,← tadd,Units.val_mul]
  have ht := (level_torus_iff hp (a := (a ∘ Fin.revPerm) + a) (s := -s)).mpr (fun i => by
    simp only [Pi.add_apply,Function.comp_apply,Fin.revPerm_apply]
    have := abs_le.mp (ha i)
    omega)
  simpa only [zero_add] using (level_zero_integral (inv_mem hD)).mul ht

lemma rotated_level {x : Vertex hp n} {g : GeneralLinear n E} {a : Fin n → ℤ}
    (hx : coord hp (rep x) = a) {R m : ℤ} (hR : 0 ≤ R) (hm : 0 ≤ m)
    (hg : Bounded hp R g) (ht : Bounded hp m ((rep x)⁻¹ * g * theta c hc n (rep x))) :
    let L := (axis hp x)⁻¹ * g * theta c hc n (axis hp x)
    Level (valuation E) π (-m + -(2*n*R+2*n*m)) ((torus π a)⁻¹.val * L.val * (torus π a).val) := by
  intro L
  obtain ⟨l,hl,he⟩ := axis_eq hp x
  have hh := t_level hp c hc (a := a) (s := 2*n*R+2*n*m) (by rw [← hx]; exact diagonal_diff hp c hc hR hm hg ht)
  have hz := Level.both hl (theta_integral c hc (inv_mem hl)) ((bounded_iff hp).mp ht).1
  rw [hx] at he
  rw [← Units.val_mul,← Units.val_mul] at hz
  have hz' : l * ((rep x)⁻¹ * g * theta c hc n (rep x)) * theta c hc n l⁻¹ =
      (torus π a)⁻¹ * L * theta c hc n (torus π a) := by
    unfold L
    rw [he,map_mul,map_mul,map_inv]
    group
  rw [hz'] at hz
  have hw := hz.mul hh
  rw [← Units.val_mul,show (torus π a)⁻¹ * L * theta c hc n (torus π a) *
    ((theta c hc n (torus π a))⁻¹ * torus π a) = (torus π a)⁻¹ * L * torus π a by group] at hw
  exact hw

def perturb (u : GeneralLinear n E) (D : GeneralLinear n E) : GeneralLinear n E :=
  u * D * (theta c hc n u)⁻¹

def packMap (u : GeneralLinear n E) (π : Eˣ) (b : ℕ) (M : Mat) : Mat :=
  u.val + (π : E)^b • (M * (theta c hc n u).val)

def depth (n R m : ℕ) := 1 + R + m + 2*n*R + 2*n*m

theorem pack_mem {x : Vertex hp n} {g : GeneralLinear n E} {a : Fin n → ℤ}
    (hx : coord hp (rep x) = a) {R m : ℕ}
    (hg : Bounded hp R g) (ht : Bounded hp m ((rep x)⁻¹ * g * theta c hc n (rep x)))
    {d : Fin n → ℤ} (hd : ∀ i, 0 ≤ d i) {z : E} (hz : valuation E z ≤ 1) :
    packMap c hc (axis hp x) π (depth n R m)
      (g.val + z • (perturb c hc (axis hp x) (torus π d)).val) ∈ packet hp x a := by
  let u := axis hp x
  let L := u⁻¹ * g * theta c hc n u
  let M := L.val + z • (torus π d).val
  have hl : Level (valuation E) π (-(R:ℤ)) L.val :=
    Level.both (inv_mem (axis_mem hp x)) (theta_integral c hc (axis_mem hp x)) ((bounded_iff hp).mp hg).1
  have hd' : Level (valuation E) π 0 (z • (torus π d).val) := by
    have he := ((level_torus_iff hp).mpr hd).smul (s := 0) (z := z) (by rwa [zpow_zero])
    rwa [zero_add] at he
  have hM : Level (valuation E) π (-(R:ℤ)) M := hl.add (hd'.weaken hp.1 (by omega))
  have he : (torus π a)⁻¹.val * (torus π d).val * (torus π a).val = (torus π d).val := by
    rw [← Units.val_mul, ← Units.val_mul, mul_assoc, ← tadd, add_comm, tadd, inv_mul_cancel_left]
  have hM' : Level (valuation E) π (-(m:ℤ) + -(2*n*R+2*n*m))
      ((torus π a)⁻¹.val * M * (torus π a).val) := by
    unfold M
    rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,he]
    exact (rotated_level hp c hc hx (by positivity) (by positivity) hg ht).add
      (hd'.weaken hp.1 (by have : (0:ℤ) ≤ 2*n*R+2*n*m := (by positivity); omega))
  have hv : valuation E ((π : E)^depth n R m) ≤ valuation E (π : E)^((depth n R m : ℕ) : ℤ) := by
    rw [map_pow,zpow_natCast]
  have h1 := (hM.smul hv).weaken hp.1 (s := 1) (by unfold depth; push_cast; nlinarith)
  have h2 := (hM'.smul hv).weaken hp.1 (s := 1) (by unfold depth; push_cast; omega)
  rw [← smul_mul_assoc, ← mul_smul_comm] at h2
  convert packet_mem hp hx h1 h2 using 1
  unfold packMap M L perturb
  simp only [u,Units.val_mul,mul_add,add_mul,mul_one,mul_smul_comm,smul_mul_assoc,
    mul_assoc,Units.inv_mul,mul_one]
  simp only [← mul_assoc,Units.mul_inv,one_mul]

end Langlands.Shimura.ClozelPadicPlace.Lattice

namespace Langlands.Shimura.ClozelPadicPlace.Lattice
open GeneralLinear GeneralLinear.Iwasawa ValuativeRel MeasureTheory MeasureTheory.Measure Set

section
variable {X ι : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [IsFiniteMeasureOnCompacts ν]

lemma finite_overlap (I : Finset ι) (S : ι → Set X) (hS : ∀ i, IsCompact (S i)) {D : ℕ}
    (h : ∀ x, ∀ J : Finset ι, (∀ i ∈ J, x ∈ S i) → J.card ≤ D) :
    ∑ i ∈ I, ν.real (S i) ≤ D * ν.real (⋃ i ∈ I, S i) := by
  classical
  let U := ⋃ i ∈ I, S i
  have hu : IsCompact U := I.finite_toSet.isCompact_biUnion (fun i _ => hS i)
  let f (s : Set X) := s.indicator (fun _ => (1 : ℝ))
  have hf {s : Set X} (hs : IsCompact s) : Integrable (f s) ν :=
    (integrableOn_const hs.measure_ne_top).integrable_indicator hs.measurableSet
  have he {s : Set X} (hs : IsCompact s) : ∫ x, f s x ∂ν = ν.real s := by
    simp [f, integral_indicator hs.measurableSet]
  calc _ = ∫ x, ∑ i ∈ I, f (S i) x ∂ν := by
            rw [integral_finsetSum _ (fun i _ => hf (hS i))]
            exact Finset.sum_congr rfl fun i _ => (he (hS i)).symm
       _ ≤ ∫ x, (D : ℝ) * f U x ∂ν := by
            apply integral_mono (integrable_finsetSum _ (fun i _ => hf (hS i))) ((hf hu).const_mul D)
            intro x
            dsimp only
            by_cases hx : x ∈ U
            · simp only [f,indicator_of_mem hx, mul_one,indicator_apply,← Finset.sum_filter,
                Finset.sum_const, nsmul_eq_mul]
              exact_mod_cast h x _ (fun i hi => (Finset.mem_filter.mp hi).2)
            rw [show f U x = 0 from indicator_of_notMem hx _,mul_zero,Finset.sum_eq_zero]
            intro i hi
            exact indicator_of_notMem (fun h => hx (mem_biUnion hi h)) _
       _ = _ := by rw [integral_const_mul, he hu]
end

variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  {π : Eˣ} (hp : IsUniformizingElement (valuation E) π) {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) E

def compactK (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (n : ℕ) : OpenSubgroup (GeneralLinear n E) :=
  ⟨integral E n, by rw [integral_level_zero]; exact isOpen_rankPrincipalLevel _ _ _⟩

variable [T2Space (Matrix (Fin n) (Fin n) E)] [LocallyCompactSpace (Matrix (Fin n) (Fin n) E)] [SecondCountableTopology (Matrix (Fin n) (Fin n) E)]
  [MeasurableSpace (Matrix (Fin n) (Fin n) E)] [BorelSpace (Matrix (Fin n) (Fin n) E)] (ν : Measure (Matrix (Fin n) (Fin n) E)) [ν.IsAddHaarMeasure]

lemma scalar_power (p : Eˣ) (b : ℕ) {S : Set Mat} (hS : IsCompact S) :
    ν.real ((fun M => (p : E)^b • M) '' S) = scale ν (leftAut (shift p n 1)) ^ b * ν.real S := by
  induction b with
  | zero => simp
  | succ b ih =>
    have he : (fun M => (p : E)^b.succ • M) '' S =
        leftAut (shift p n 1) '' ((fun M => (p : E)^b • M) '' S) := by
      rw [Set.image_image]
      apply congrArg (· '' S)
      funext M
      rw [pow_succ', mul_smul]
      change _ = (shift p n 1).val * _
      ext i j
      simp [shift,torus_val,Matrix.diagonal_mul]
    rw [he,volume_image ν _ (hS.image (show Continuous (fun M : Mat => (p : E)^b • M) by fun_prop)),ih,pow_succ',mul_assoc]

variable {k : Type} [Field k] [Algebra k E] [TopologicalSpace k] [IsModuleTopology k E]
  (c : E ≃ₐ[k] E) (hc : ∀ x, c (c x) = x)

lemma pack_volume (b : ℕ) {u : GeneralLinear n E} (hu : u ∈ integral E n)
    {S : Set Mat} (hS : IsCompact S) :
    ν.real (packMap c hc u π b '' S) = scale ν (leftAut (shift π n 1))^b * ν.real S := by
  let v := theta c hc n u
  have hv : v ∈ compactK E n := theta_integral c hc hu
  have hr := volume_right ν (BaseChange.isOpenEmbedding_generalLinearVal E E n)
    (compactK E n) (isCompact_integralRange E n) hv hS
  have he : packMap c hc u π b '' S =
      (u.val + ·) '' ((fun M => (π : E)^b • M) '' ((· * v.val) '' S)) := by
    rw [Set.image_image,Set.image_image]; rfl
  rw [he,volume_add,scalar_power ν π b (hS.image (show Continuous (fun M : Mat => M * v.val) by fun_prop)),hr]

variable {ι : Type}

lemma mass_by_type (I : Finset ι) (z : ι → E) (hz : ∀ i, valuation E (z i) ≤ 1)
    (a d : Fin n → ℤ) (hd : ∀ i, 0 ≤ d i) (S : Vertex hp n → Set (GeneralLinear n E))
    (hS : ∀ x, IsCompact (S x)) {R m D : ℕ}
    (hB : ∀ x, ∀ g ∈ S x, Bounded hp R g ∧ Bounded hp m ((rep x)⁻¹*g*theta c hc n (rep x)))
    (ho : ∀ (u : GeneralLinear n E), u ∈ integral E n → ∀ (x : Vertex hp n) (M : Mat)
      (J : Finset ι), (∀ i ∈ J, ∃ g ∈ S x, M = g.val + z i • (perturb c hc u (torus π d)).val) →
        J.card ≤ D) :
    (I.card : ℝ) * scale ν (leftAut (shift π n 1)) ^ depth n R m *
      (∑ x ∈ ofType hp a, ν.real (Units.val '' S x)) ≤ D * ν.real (Units.val '' (integral E n : Set (GeneralLinear n E))) := by
  let A (x : Vertex hp n) (i : ι) :=
    (z i • (perturb c hc (axis hp x) (torus π d)).val + ·) '' (Units.val '' S x)
  let T (x : Vertex hp n) := ⋃ i ∈ I, A x i
  let U (x : Vertex hp n) := packMap c hc (axis hp x) π (depth n R m) '' T x
  have ha (x i) : IsCompact (A x i) := ((hS x).image Units.continuous_val).image
    (continuous_const.add continuous_id)
  have ht (x) : IsCompact (T x) := I.finite_toSet.isCompact_biUnion fun _ _ => ha x _
  have hu (x) : IsCompact (U x) := (ht x).image (by unfold packMap; fun_prop)
  have he (x i M) (h : M ∈ A x i) : ∃ g ∈ S x,
      M = g.val + z i • (perturb c hc (axis hp x) (torus π d)).val := by
    obtain ⟨_,⟨g,hg,rfl⟩,rfl⟩ := h
    exact ⟨g,hg,add_comm _ _⟩
  have hmem {x : Vertex hp n} (hx : x ∈ ofType hp a) : U x ⊆ packet hp x a := by
    rintro _ ⟨M,hM,rfl⟩
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp hM
    obtain ⟨g,hg,rfl⟩ := he x i M hi
    exact pack_mem hp c hc ((mem_type hp).mp hx) (hB x g hg).1 (hB x g hg).2 hd (hz i)
  have hdis : (ofType hp a : Set (Vertex hp n)).PairwiseDisjoint U := by
    intro x hx y hy hne
    apply Set.disjoint_left.mpr
    intro M h1 h2
    obtain ⟨u,_,rfl,hx'⟩ := hmem hx h1
    obtain ⟨v,_,hv,hy'⟩ := hmem hy h2
    have : v = u := Units.ext hv
    subst v
    exact hne (hx'.symm.trans hy')
  have hsub : (⋃ x ∈ ofType hp a, U x) ⊆ Units.val '' (integral E n : Set (GeneralLinear n E)) := by
    intro M h
    obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨u,hu,he',_⟩ := hmem hx h
    exact ⟨u,hu,he'⟩
  have hsum := measureReal_mono (μ := ν) hsub ((isCompact_integralRange E n).image Units.continuous_val).measure_ne_top
  rw [measureReal_biUnion_finset hdis (fun x _ => (hu x).measurableSet) (fun x _ => (hu x).measure_ne_top)] at hsum
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg D))
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have hf := finite_overlap ν I (A x) (ha x) (fun M J h => ho _ (axis_mem hp x) x M J
    (fun i hi => he x i M (h i hi)))
  simp only [A,volume_add,Finset.sum_const,nsmul_eq_mul] at hf
  have hv : ν.real (U x) = scale ν (leftAut (shift π n 1)) ^ depth n R m * ν.real (T x) :=
    pack_volume ν c hc _ (axis_mem hp x) (ht x)
  rw [hv,mul_left_comm (D : ℝ),mul_comm (I.card : ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hf (pow_nonneg (scale_pos ν _).le _)

end Langlands.Shimura.ClozelPadicPlace.Lattice

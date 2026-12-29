import Langlands.Endoscopy.Classification.LocalPrincipalFamily
import Langlands.Endoscopy.Classification.LocalPrincipalRowsProof
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Endoscopy.LieKernel.RegularNull
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct

/-! # Extending a central family of measured rows to the identity parameter -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open MeasureTheory QuotientIntegration SimultaneousTransfer BaseChange HarmonicAnalysis Filter
open scoped NNReal ENNReal _root_.Topology
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u g r b d
variable {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
  {θ : MulAut G.X} {τ : MulAut M.X}

set_option maxHeartbeats 800000

private theorem shifted_conj (z : Subgroup.center M.X) (l m : M.X) :
    (TwistedSpace.ofAut τ).conj l (z.val * m) =
      z.val * (TwistedSpace.ofAut τ).conj l m := by
  change l⁻¹ * (z.val * m) * τ l = z.val * (l⁻¹ * m * τ l)
  rw [← mul_assoc, Subgroup.mem_center_iff.mp z.property l⁻¹]
  simp only [mul_assoc]

private theorem shifted_centralizer (z : Subgroup.center M.X) (m : M.X) :
    (TwistedSpace.ofAut τ).centralizer m = (TwistedSpace.ofAut τ).centralizer (z.val * m) := by
  ext l
  change (TwistedSpace.ofAut τ).conj l m = m ↔
    (TwistedSpace.ofAut τ).conj l (z.val * m) = z.val * m
  rw [shifted_conj, mul_right_inj]

private theorem translate_integrable (x y : M.X)
    {A B : Subgroup M.X} (ha : A ≤ (TwistedSpace.ofAut τ).centralizer x)
    (hb : B ≤ (TwistedSpace.ofAut τ).centralizer y) (h : A = B)
    (μ : OrbitMeasure M.haar A) (ν : OrbitMeasure M.haar B) (hμ : HEq μ ν)
    (z : Subgroup.center M.X) (hxy : x = z.val * y)
    (hi : ∀ f : SchwartzBruhat M.X,
      Integrable (weightedOrbit (TwistedSpace.ofAut τ) y hb 1 f) ν.ν)
    (f : SchwartzBruhat M.X) :
    Integrable (weightedOrbit (TwistedSpace.ofAut τ) x ha 1 f) μ.ν := by
  subst B
  obtain rfl := eq_of_heq hμ
  let L := Homeomorph.mulLeft z.val
  let F := SchwartzBruhat.compLeftInverse f L L.symm L.continuous L.symm.continuous
    L.symm_apply_apply
  have e : weightedOrbit (TwistedSpace.ofAut τ) x ha 1 f =
      weightedOrbit (TwistedSpace.ofAut τ) y hb 1 F := by
    have hω : A ≤ (1 : M.X →* ℂˣ).ker := fun _ _ => rfl
    simp only [weightedOrbit, dite_eq_left hω]
    funext q
    induction q using Quotient.inductionOn with
    | _ l =>
      rw [descend_mk, descend_mk]
      have hf : f ((TwistedSpace.ofAut τ).conj l x) = F ((TwistedSpace.ofAut τ).conj l y) := by
        rw [hxy, shifted_conj]
        rfl
      exact congrArg ((↑((1 : M.X →* ℂˣ) l) : ℂ) * ·) hf
  rw [e]
  exact hi F

private theorem cast_orbit_measure {A B : Subgroup M.X}
    (h : A = B) (ν : OrbitMeasure M.haar B) :
    ∃ μ : OrbitMeasure M.haar A, HEq μ ν := by
  subst B
  exact ⟨ν,HEq.rfl⟩

private theorem unshift (z : Subgroup.center M.X) (y : Orbit M τ) :
    ∃ x, Orbit.Shift z x y := by
  let := y.second
  let m := (z⁻¹).val * y.point
  have hm : y.point = z.val * m := (mul_inv_cancel_left z.val y.point).symm
  have h : (TwistedSpace.ofAut τ).centralizer m = (TwistedSpace.ofAut τ).centralizer y.point :=
    (shifted_centralizer z m).trans (congrArg (TwistedSpace.ofAut τ).centralizer hm.symm)
  obtain ⟨μ,he⟩ := cast_orbit_measure (M := M) h y.measure
  let x : Orbit M τ := {
    point := m
    measure := μ
    discriminant := y.discriminant
    positive := y.positive
    integrable := translate_integrable (τ := τ) m y.point le_rfl le_rfl h μ y.measure he
      z⁻¹ rfl y.integrable }
  exact ⟨x,hm,rfl,he.symm⟩

private theorem shift_unique {z : Subgroup.center M.X} {x y t : Orbit M τ}
    (hy : Orbit.Shift z x y) (ht : Orbit.Shift z x t) : y = t := by
  have hp := hy.1.trans ht.1.symm
  have hd := hy.2.1.trans ht.2.1.symm
  have he := hy.2.2.trans ht.2.2.symm
  cases y
  cases t
  dsimp only at hp hd he
  cases hp
  cases hd
  cases eq_of_heq he
  rfl

private theorem shift_list (z : Subgroup.center M.X) (s : Finset (Orbit M τ)) :
    ∃ t : Finset (Orbit M τ), ∃ e : t ≃ s, ∀ x, Orbit.Shift z x.val (e x).val :=
  listOfLifts s (Orbit.Shift z) (fun y _ => unshift z y)
    (fun _ _ _ hy ht => Subtype.ext (shift_unique hy ht))

private theorem untranslate (z : Subgroup.center M.X) (w : Subgroup.center N.X)
    (c : ℂˣ) (U : Row M N τ) : ∃ R, Row.Translate z w c R U := by
  classical
  obtain ⟨s,e,he⟩ := shift_list z U.source
  obtain ⟨t,f,hf⟩ := shift_list w U.target
  let δ : Orbit M τ → ℂˣ := fun x => if h : x ∈ s then c⁻¹ * U.factor (e ⟨x,h⟩).val else 1
  obtain ⟨y,hy⟩ := U.nonempty
  let R : Row M N τ := ⟨s,t,⟨_,(f.symm ⟨y,hy⟩).property⟩,δ⟩
  refine ⟨R,e,f,fun x => ⟨he x,?_⟩,hf⟩
  change U.factor (e x).val = c * δ x.val
  rw [show δ x.val = c⁻¹ * U.factor (e x).val from dite_eq_left x.property, mul_inv_cancel_left]

private theorem measure_unique [SecondCountableTopology M.X] {A B : Subgroup M.X}
    (μ : OrbitMeasure M.haar A) (ν : OrbitMeasure M.haar B) (h : A = B) (D : Set M.X)
    (hp : 0 < μ.dh (Subtype.val ⁻¹' D)) (hf : μ.dh (Subtype.val ⁻¹' D) ≠ ∞)
    (he : μ.dh (Subtype.val ⁻¹' D) = ν.dh (Subtype.val ⁻¹' D)) : HEq ν μ := by
  subst B
  let : LocallyCompactSpace A := μ.closed.locallyCompactSpace
  let : SecondCountableTopology A := inferInstanceAs (SecondCountableTopology (A : Set M.X))
  let c := Measure.haarScalarFactor ν.dh μ.dh
  have hc : ν.dh = c • μ.dh := Measure.isMulLeftInvariant_eq_smul _ _
  have h1 : c = 1 := by
    rw [hc, Measure.smul_apply] at he
    apply ENNReal.coe_injective
    rw [ENNReal.coe_one]
    apply (ENNReal.mul_left_inj hp.ne' hf).mp
    rw [one_mul]
    exact he.symm
  rw [h1, one_smul] at hc
  obtain ⟨hA,m,q,hq⟩ := μ
  obtain ⟨_,n,r,hr⟩ := ν
  change n = m at hc
  subst n
  have eq := IsCompatible.unique hA hq hr
  subst r
  rfl

private theorem volume_eq (P : Descent G θ M τ) {x : Orbit M τ} {X : Orbit G θ}
    (h : P.Extends x X) (K : Set G.X) (hK : IsCompact K) :
    x.measure.dh (Subtype.val ⁻¹' (P.chart.i ⁻¹' K)) = X.measure.dh (Subtype.val ⁻¹' K) := by
  obtain ⟨e, he, hp⟩ := h.2.1
  have hpre : Subtype.val ⁻¹' (P.chart.i ⁻¹' K) = e ⁻¹' (Subtype.val ⁻¹' K) := by
    ext m
    simp only [Set.mem_preimage, he]
  rw [hpre]
  exact hp.measure_preimage (hK.measurableSet.preimage measurable_subtype_coe).nullMeasurableSet

private theorem along_shift {P : Descent G θ M τ} {z : Subgroup.center M.X}
    {x y : Orbit M τ} {X Y : Orbit G θ} (hx : P.Extends x X) (hy : P.Extends y Y)
    (h : P.Along z X Y) : Orbit.Shift z x y := by
  let := x.second
  obtain ⟨m,hm,hn,⟨K,hK,hp,hv⟩,hd⟩ := h
  have hj : Function.Injective P.chart.j := by
    rw [funext P.inclusion]
    exact P.chart.inj
  have ex := hj (hm.symm.trans hx.1)
  subst m
  have ey := hj (hy.1.symm.trans hn)
  refine ⟨ey,?_,?_⟩
  · obtain ⟨a,ha,da⟩ := hx.2.2
    obtain ⟨b,hb,db⟩ := hy.2.2
    have hz := hd a b ha (ey ▸ hb)
    rw [← ey] at hz
    have dx : X.discriminant = x.discriminant * P.chart.root x.point * (a : ℝ) := by
      exact_mod_cast da
    have dy : Y.discriminant = y.discriminant * P.chart.root y.point * (b : ℝ) := by
      exact_mod_cast db
    rw [dx,dy] at hz
    have p : 0 < (P.chart.root x.point : ℝ) := P.chart.positive _
    have q : 0 < (P.chart.root y.point : ℝ) := P.chart.positive _
    have r : 0 < (a : ℝ) := ha.1
    have s : 0 < (b : ℝ) := hb.1
    apply mul_right_cancel₀ (mul_pos (mul_pos p r) (mul_pos q s)).ne'
    linear_combination -hz
  · have he : (TwistedSpace.ofAut τ).centralizer x.point =
        (TwistedSpace.ofAut τ).centralizer y.point := by
      rw [ey]
      exact shifted_centralizer _ _
    apply measure_unique (M := M) x.measure y.measure he (P.chart.i ⁻¹' K)
    · rwa [volume_eq P hx K hK]
    · rw [volume_eq P hx K hK]
      exact (X.measure.haar.lt_top_of_isCompact
        (X.measure.closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK)).ne
    · rwa [volume_eq P hx K hK, volume_eq P hy K hK]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

-- At a specified source entry the list is nonempty, so the base normalization applies.
private theorem factor_eq {U : Row M N τ} {S : Row G H θ} {e : U.source ≃ S.source}
    (h : U.Factors F S e) (x : U.source) : U.factor x.val = S.factor (e x).val := by
  obtain ⟨b,B,hb,hB,hr,hp,hbase⟩ := h
  obtain ⟨x₀,h₀⟩ := hbase ⟨x.val,x.property⟩
  have compare := Bifactor.leviBifactor b B (fun i j => e i = j)
    (by rintro i _ rfl; exact hr i)
    (by rintro i _ rfl j _ rfl; exact hp i j)
  simpa only [one_mul] using compare.2 _ _ 1 hb hB
    ⟨x₀,e x₀,rfl,by simpa only [one_mul] using h₀⟩ x (e x) rfl

private theorem translate_of_along
    {P : Descent G θ M τ} {Q : Descent H 1 N 1} {z : Subgroup.center M.X}
    {w : Subgroup.center N.X} {c : ℂˣ} {S T : Row G H θ} {U V : Row M N τ}
    (hu : U.Restricts F P Q S) (hv : V.Restricts F P Q T) (h : S.Along P Q z w c T) :
    U.Translate z w c V := by
  obtain ⟨e,f,he,hf,hu⟩ := hu
  obtain ⟨i,j,hi,hj,hv⟩ := hv
  obtain ⟨a,b,ha,hb'⟩ := h
  refine ⟨(e.trans a).trans i.symm, (f.trans b).trans j.symm, ?_, ?_⟩
  · intro x
    have hix := hi (i.symm (a (e x)))
    rw [i.apply_symm_apply] at hix
    refine ⟨along_shift (he x) hix (ha (e x)).1, ?_⟩
    change V.factor (i.symm (a (e x))).val = c * U.factor x.val
    rw [factor_eq hv, i.apply_symm_apply, factor_eq hu, (ha (e x)).2]
  · intro y
    have hjy := hj (j.symm (b (f y)))
    rw [j.apply_symm_apply] at hjy
    exact along_shift (hf y) hjy (hb' (f y))

private theorem shift_comp {z z' : Subgroup.center M.X} {x y t : Orbit M τ}
    (h : Orbit.Shift z x y) (k : Orbit.Shift z' y t) : Orbit.Shift (z' * z) x t := by
  refine ⟨?_,k.2.1.trans h.2.1,k.2.2.trans h.2.2⟩
  rw [k.1,h.1,Subgroup.coe_mul,mul_assoc]

private theorem translate_comp {z z' : Subgroup.center M.X} {w w' : Subgroup.center N.X}
    {c c' : ℂˣ} {R U V : Row M N τ} (h : R.Translate z w c U) (k : U.Translate z' w' c' V) :
    R.Translate (z' * z) (w' * w) (c' * c) V := by
  obtain ⟨e,f,he,hf⟩ := h
  obtain ⟨i,j,hi,hj⟩ := k
  refine ⟨e.trans i,f.trans j,fun x => ⟨shift_comp (he x).1 (hi (e x)).1,?_⟩,
    fun y => shift_comp (hf y) (hj (f y))⟩
  rw [Equiv.trans_apply, (hi (e x)).2, (he x).2, mul_assoc]

private theorem avoid_roots {p : Polynomial F} (hp : p ≠ 0) {q : Fˣ → Prop}
    (hq : ∀ᶠ a in 𝓝 (1 : Fˣ), q a) : ∃ a : Fˣ, q a ∧ p.eval (a : F) ≠ 0 := by
  classical
  let := LieKernel.RegularNull.nhdsNE_neBot F 1
  have h : Units.val '' {a : Fˣ | q a} ∈ 𝓝 (1 : F) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := F)).image_mem_nhds.mpr hq
  by_contra! hn
  apply infinite_of_mem_nhds 1 h
  apply p.roots.toFinset.finite_toSet.subset
  rintro _ ⟨a,ha,rfl⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hn a ha))

/-- Recover a Levi row in the enlarged locus, including when the exceptional
polynomial vanishes at the identity. -/
theorem centralFamily : CentralFamilyStatement.{u,g,r,b,d} := by
  intro F _ _ _ _ G H M N θ τ _ _ _ _ P Q rows z w χ t S hs
  obtain ⟨-,hs,hχ,p,hp,ht⟩ := hs
  obtain ⟨U,hu⟩ := measuredRows P Q S hs
  obtain ⟨R,hr⟩ := untranslate (z t) (w t) (χ t) U
  refine ⟨R,?_,U,hu,hr⟩
  intro J K
  have hz : ∀ᶠ a in 𝓝 (1 : Fˣ), (z a).val ∈ J := by
    have h : Continuous fun a => (z a).val := continuous_subtype_val.comp z.continuous
    exact h.continuousAt (J.isOpen.mem_nhds (by simp))
  have hw : ∀ᶠ a in 𝓝 (1 : Fˣ), (w a).val ∈ K := by
    have h : Continuous fun a => (w a).val := continuous_subtype_val.comp w.continuous
    exact h.continuousAt (K.isOpen.mem_nhds (by simp))
  have hc : ∀ᶠ a in 𝓝 (1 : Fˣ), χ a = 1 := by
    simpa only [map_one] using (IsLocallyConstant.iff_eventually_eq χ).mp hχ 1
  obtain ⟨a,⟨ha,ha',ha'',ha₀⟩,hpa⟩ := avoid_roots hp (hz.and (hw.and (hc.and ht)))
  obtain ⟨T,hT,ht',hST⟩ := ha₀ hpa
  obtain ⟨V,hv⟩ := measuredRows P Q T ht'
  have hv' := translate_comp hr (translate_of_along hu hv hST)
  rw [← map_mul, ← map_mul, ← map_mul, div_mul_cancel, ha''] at hv'
  obtain ⟨e,f,he,hf⟩ := hv'
  exact ⟨z a,w a,ha,ha',V,⟨T,hT,hv⟩,e,f,fun x =>
    ⟨(he x).1, ((he x).2.trans (one_mul _)).symm⟩,hf⟩

end Langlands.Endoscopy.Classification.PrincipalCuts


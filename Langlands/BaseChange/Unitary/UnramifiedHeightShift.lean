import Langlands.BaseChange.Unitary.UnramifiedModulusProduct
import Langlands.BaseChange.Unitary.UnramifiedSimpleCellGeometryProof
import Langlands.BaseChange.Unitary.SimilitudeRootSigns

/-! # The shift of large simple root balls under conjugation -/

noncomputable section

open Topology Set Langlands.Group.RelativeWeyl Langlands.ClosedSemidirect

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open BorelData

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} {D : RationalRootModel M R}
  [NonarchimedeanGroup G] [LocallyCompactSpace G]

namespace HeightShift

variable (hB : B.IsIwasawa) (i : Fin R.count)

def value (m : B.borel.M) : ℤ := R.root i (T.valuation m).toAdd

def height (g : G) : ℤ := value i (B.borel.projection (hB.iwasawaBorel g))

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem value_mul (m l : B.borel.M) : value i (m * l) = value i m + value i l := by
  simp [value]

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem value_inv (m : B.borel.M) : value i m⁻¹ = -value i m := by simp [value]

theorem height_eq (p : B.borel.P) {a : G} (ha : a ∈ B.level.subgroup) :
    height hB i ((p : G) * a) = value i (B.borel.projection p) := by
  let q := hB.iwasawaBorel ((p : G) * a)
  have he : ((p⁻¹ * q : B.borel.P) : G) = a * hB.iwasawaLevel ((p : G) * a) := by
    simp [q, IsIwasawa.iwasawaBorel, mul_assoc]
  have hk : B.borel.projection (p⁻¹ * q) ∈ T.valuation.ker := by
    rw [T.ker_valuation]
    apply hB.projection_mem
    rw [he]
    exact B.level.subgroup.mul_mem ha (hB.iwasawaLevel_mem _)
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at hk
  unfold height value
  rw [hk]

theorem height_left (p : B.borel.P) (g : G) :
    height hB i ((p : G) * g) = value i (B.borel.projection p) + height hB i g := by
  have he : (p : G) * g = ((p * hB.iwasawaBorel g : B.borel.P) : G) * (hB.iwasawaLevel g)⁻¹ := by
    simp [IsIwasawa.iwasawaBorel, mul_assoc]
  rw [he, height_eq hB i _ (B.level.subgroup.inv_mem (hB.iwasawaLevel_mem g)), map_mul, value_mul]
  rfl

theorem height_torus (m : B.borel.M) (g : G) :
    height hB i ((m : G) * g) = value i m + height hB i g := by
  simpa only [Triple.sectionM_val, Triple.projection_sectionM] using
    height_left hB i (B.borel.sectionM m) g

theorem continuous_height : Continuous (height hB i) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  let p := hB.iwasawaBorel g
  have hp : (p : G)⁻¹ * g ∈ B.level.subgroup := by
    simpa [p, IsIwasawa.iwasawaBorel, mul_assoc] using B.level.subgroup.inv_mem (hB.iwasawaLevel_mem g)
  have ho : IsOpen {x : G | (p : G)⁻¹ * x ∈ B.level.subgroup} :=
    B.level.openSubgroup.isOpen.preimage (continuous_const.mul continuous_id)
  apply (continuousAt_const (y := value i (B.borel.projection p))).congr
  filter_upwards [ho.mem_nhds hp] with x hx
  simpa using (height_eq hB i p (a := (p : G)⁻¹ * x) hx).symm

variable {i} {s : B.WeylRepresentative}

/-- The right translation changes the height by its Borel value off a compact subset
of the simple cell. -/
theorem outside (D : RationalRootModel M R) (hi : i ∈ R.simple)
    (hs : s.classOf = R.reflection i) (m : B.borel.M) :
    ∃ C : Set (B.intertwiningRadical s), IsCompact C ∧
      ∀ x : B.intertwiningRadical s, x ∉ C →
        height hB i ((s.element : G)⁻¹ * x * m) = value i m + height hB i ((s.element : G)⁻¹ * x) := by
  let U := B.intertwiningRadical s
  let w := (s.element : G)⁻¹
  let A := (B.level.subgroup : Set G) ∩
    {g | height hB i (g * m) ≠ value i m + height hB i g}
  have hA : IsCompact A := by
    apply B.level.isCompact.inter_right
    have hl : Continuous (fun g : G => height hB i (g * m)) :=
      (continuous_height hB i).comp (continuous_id.mul continuous_const)
    have hr : Continuous (fun g : G => value i m + height hB i g) :=
      continuous_const.add (continuous_height hB i)
    have ho := (isOpen_discrete ({0} : Set ℤ)).preimage (hl.sub hr)
    convert ho.isClosed_compl using 1
    ext g
    simp [sub_eq_zero]
  have ha : Disjoint A (B.borel.P : Set G) := by
    apply Set.disjoint_left.mpr
    intro g hg hp
    apply hg.2
    have he := height_left hB i ⟨g, hp⟩ (m : G)
    have he' := height_left hB i ⟨g, hp⟩ 1
    have ht := height_torus hB i m 1
    simp only [mul_one] at he' ht
    rw [he, he', ht]
    abel
  let cell := fun p : B.borel.P × U => (p.1 : G) * w * (p.2 : G)
  obtain ⟨hemb, _, hclosed⟩ := unramifiedSimpleCellGeometry R M D i hi s hs
  have hk : IsCompact (cell ⁻¹' A) := by
    apply (show IsEmbedding cell from hemb).isCompact_iff.mpr
    rw [Set.image_preimage_eq_inter_range, show A ∩ range cell =
        A ∩ ((B.borel.P : Set G) ∪ range cell) from by
      rw [inter_union_distrib_left, ha.inter_eq, empty_union]]
    exact hA.inter_right hclosed
  refine ⟨_, hk.image continuous_snd, ?_⟩
  intro x hx
  by_contra hb
  apply hx
  let p := (hB.iwasawaBorel (w * x))⁻¹
  refine ⟨(p, x), ?_, rfl⟩
  change (p : G) * w * x ∈ A
  rw [mul_assoc]
  refine ⟨?_, ?_⟩
  · simpa [p, IsIwasawa.iwasawaBorel, mul_assoc] using
      B.level.subgroup.inv_mem (hB.iwasawaLevel_mem (w * x))
  · change height hB i ((p : G) * (w * x) * m) ≠ value i m + height hB i ((p : G) * (w * x))
    rw [mul_assoc, height_left, height_left, add_left_comm (value i m)]
    exact fun h => hb (add_left_cancel h)

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem valuation_conj (m : B.borel.M) :
    T.valuation (B.leviConj s.element m) = R.action s.classOf⁻¹ (T.valuation m) := by
  rw [← R.valuation_equivariant]
  congr 1
  apply Subtype.ext
  rw [WeylRepresentative.classOf, ← QuotientGroup.mk_inv, torusAction_mk_apply]
  simp [leviConj_apply]

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem value_conj (hs : s.classOf = R.reflection i) (m : B.borel.M) :
    value i (B.leviConj s.element m) = -value i m := by
  unfold value
  rw [valuation_conj (R := R), hs]
  have he := RationalRootModel.root_reflection_inv R i i (T.valuation m).toAdd
  rw [R.coroot_pairing] at he
  exact he.trans (by ring)

include hB in
/-- Conjugation translates sufficiently large balls by the root valuation. -/
theorem preimage (D : RationalRootModel M R) (hi : i ∈ R.simple)
    (hs : s.classOf = R.reflection i) (m : B.borel.M) (r : ℕ) (hr : value i m = r)
    (d : B.intertwiningRadical s → ℕ)
    (hd : ∀ x : B.intertwiningRadical s, ∃ p : B.borel.P, ∃ κ : B.level.subgroup,
        (s.element : G)⁻¹ * (x : G) = (p : G) * κ ∧
        T.valuation (B.borel.projection p) = Multiplicative.ofAdd (d x • R.coroot i)) :
    ∃ b : ℕ, ∀ n : ℕ, b ≤ n →
      (HaarModulus.normalizerConj (B.intertwiningRadical s)
        ⟨m, le_normalizer_intertwiningRadical D.normalizes_opposite s m.property⟩) ⁻¹'
          {x | d x ≤ n} = {x | d x ≤ n + r} := by
  let U := B.intertwiningRadical s
  let φ := HaarModulus.normalizerConj U
    ⟨m, le_normalizer_intertwiningRadical D.normalizes_opposite s m.property⟩
  let w := (s.element : G)⁻¹
  let f := fun x : U => height hB i (w * x)
  have hf : Continuous f := (continuous_height hB i).comp (continuous_const.mul continuous_subtype_val)
  have he (x : U) : f x = 2 * (d x : ℤ) := by
    obtain ⟨p, κ, h, h'⟩ := hd x
    change height hB i ((s.element : G)⁻¹ * x) = _
    rw [h, height_eq hB i p κ.2, value, h']
    change R.root i (d x • R.coroot i) = _
    rw [map_nsmul, R.coroot_pairing, nsmul_eq_mul, mul_comm]
  obtain ⟨C, hC, ho⟩ := outside hB D hi hs m⁻¹
  obtain ⟨b, hb⟩ := (hC.union (hC.image φ.continuous)).bddAbove_image hf.continuousOn
  refine ⟨b.toNat, ?_⟩
  intro n hn
  ext x
  change d (φ x) ≤ n ↔ d x ≤ n + r
  by_cases hx : x ∈ C
  · have h₁ : f x ≤ b := hb (mem_image_of_mem f (Or.inl hx))
    have h₂ : f (φ x) ≤ b := hb (mem_image_of_mem f (Or.inr (mem_image_of_mem φ hx)))
    rw [he] at h₁ h₂
    omega
  · have hw : w * (φ x : G) = (B.leviConj s.element m : G) * (w * x * (↑m⁻¹ : G)) := by
      simp only [w, φ, leviConj_apply, HaarModulus.normalizerConj_apply, Subgroup.coe_inv]
      group
    have hv : f (φ x) = -value i m + (-value i m + f x) := by
      unfold f
      rw [hw, height_torus, value_conj hs, ho x hx, value_inv]
    rw [he, he, hr] at hv
    omega

end HeightShift

end Langlands.BaseChange.Unitary.PrincipalSeries

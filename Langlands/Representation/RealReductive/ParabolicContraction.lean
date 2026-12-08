import Langlands.Representation.RealReductive.ParabolicSubgroups
import Langlands.Representation.RealReductive.IwasawaContraction

/-!
# The product `Z_G(A) N_q` of a parabolic pair, realized by contraction

For a parabolic pair `P` of a linear real reductive group `R : RealReductiveGroup 𝔸 G`, with
regular element `H₀ = P.regular` and `q = exp H₀`, this module realizes in the unit group `𝔸ˣ`:

* `P.leviUnits`: the image `Z_G(A)` of `P.leviSubgroup`, the elements of the image of `G` that
  commute in `𝔸` with every element of the split component `𝔞 = P.splitPart`;
* `P.contractUnits`: the contracting subgroup `N_q = {u | q⁻ᵐ u qᵐ → 1}` of the image of `G`
  (`contractionSubgroup`); it contains the image of the nilradical subgroup `N`
  (`toUnits_mem_contractUnits_of_mem_nilradicalSubgroup`), since every positive root space
  of `𝔞` is contracted by `Ad(q⁻¹)`;
* `P.parabolicUnits = P.leviUnits ⊔ P.contractUnits`, the group `Z_G(A) N_q`, which is the set of
  products `z n` with `n ∈ N_q` (`coe_parabolicUnits`), is closed (`isClosed_parabolicUnits`),
  and meets the image of the maximal compact subgroup `K` only inside `P.leviUnits`
  (`mem_leviUnits_of_mem_compact`);
* `P.leviProjection`: a chosen linear map `π₀ : 𝔸 → 𝔸` that fixes the centralizer of `q` and
  kills the contracting subspace (nothing is asserted about it elsewhere), so that `z n ↦ z` is
  recovered linearly (`leviProjection_mul`), and the continuous homomorphism
  `P.leviPart : P.parabolicUnits →* P.leviUnits`, `z n ↦ z`.

Knapp, *Representation Theory of Semisimple Groups* (1986), §V.5, printed pp. 132–133,
writes a parabolic subgroup as `S = MAN` with `𝔪 ⊕ 𝔞 = Z_𝔤(𝔞)`, and Ch. VII, §1, printed
p. 168, induces representations from `MAN`. The facts proved here about `Z_G(A) N_q` are the
ones such an induction uses: the decomposition `p = z n` is unique, `z` depends continuously
and homomorphically on `p`, and `K ∩ Z_G(A) N_q ⊆ Z_G(A)`. These three restrict to the
products `z n` with `n` in the image of `N`, which lies in `N_q`, and a function covariant under
`N_q` on the right is covariant under `N`; closedness is proved for `Z_G(A) N_q` only. The
contracting subgroup is used because it is closed by construction; this module does not
identify `N_q` with the image of `N`. The same device realizes the group `AN` of the
Iwasawa decomposition in the module `IwasawaFactors`.
-/

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology Pointwise

universe u v

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura

namespace ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-! ## The regular element and its exponential -/

/-- The regular element `H₀` as an element of the Lie algebra `𝔤`. -/
def regularLie : R.lieAlgebra :=
  ⟨P.regular, P.splitPart_le P.regular_mem⟩

theorem dagger_regular : R.dagger P.regular = P.regular :=
  P.dagger_eq _ P.regular_mem

/-- The unit `q = exp H₀` of `𝔸`. -/
def regularUnit : 𝔸ˣ :=
  expUnit 𝔸 P.regular

theorem coe_regularUnit : (P.regularUnit : 𝔸) = NormedSpace.exp P.regular :=
  coe_expUnit 𝔸 _

theorem regularUnit_mem_range : P.regularUnit ∈ R.toUnits.range :=
  ⟨R.exp P.regularLie, R.toUnits_exp _⟩

theorem dagger_units_regularUnit : R.dagger.units P.regularUnit = P.regularUnit :=
  Units.ext (by
    rw [AlgebraInvolution.units_val, coe_regularUnit, involution_apply_exp, P.dagger_regular])

theorem dagger_coe_regularUnit : R.dagger (P.regularUnit : 𝔸) = P.regularUnit :=
  congrArg Units.val P.dagger_units_regularUnit

/-! ## The centralizer `Z_G(A)` in the unit group -/

/-- **`Z_G(A)` realized in `𝔸ˣ`**: the elements of the image of `G` commuting in `𝔸` with every
element of the split component `𝔞`. It is the image of `P.leviSubgroup`
(`toUnits_mem_leviUnits_iff`). -/
def leviUnits : Subgroup 𝔸ˣ where
  carrier := {u | u ∈ R.toUnits.range ∧ ∀ H ∈ P.splitPart, Commute (u : 𝔸) H}
  one_mem' := ⟨R.toUnits.range.one_mem, fun H _ => Commute.one_left H⟩
  mul_mem' {u w} hu hw := ⟨R.toUnits.range.mul_mem hu.1 hw.1, fun H hH => by
    rw [Units.val_mul]
    exact (hu.2 H hH).mul_left (hw.2 H hH)⟩
  inv_mem' {u} hu := ⟨R.toUnits.range.inv_mem hu.1, fun H hH => (hu.2 H hH).units_inv_left⟩

theorem mem_leviUnits {u : 𝔸ˣ} :
    u ∈ P.leviUnits ↔ u ∈ R.toUnits.range ∧ ∀ H ∈ P.splitPart, Commute (u : 𝔸) H :=
  Iff.rfl

theorem leviUnits_le_range : P.leviUnits ≤ R.toUnits.range :=
  fun _ h => h.1

theorem toUnits_mem_leviUnits_iff {g : G} : R.toUnits g ∈ P.leviUnits ↔ g ∈ P.leviSubgroup := by
  rw [mem_leviUnits, P.mem_leviSubgroup]
  constructor
  · intro h H hH
    rw [R.ad_apply, (h.2 H hH).eq, mul_assoc, Units.mul_inv, mul_one]
  · intro h
    refine ⟨⟨g, rfl⟩, fun H hH => ?_⟩
    have he := h H hH
    rw [R.ad_apply] at he
    change ((R.toUnits g : 𝔸ˣ) : 𝔸) * H = H * ((R.toUnits g : 𝔸ˣ) : 𝔸)
    calc ((R.toUnits g : 𝔸ˣ) : 𝔸) * H
        = ((R.toUnits g : 𝔸ˣ) : 𝔸) * H * (((R.toUnits g)⁻¹ : 𝔸ˣ) : 𝔸) *
            ((R.toUnits g : 𝔸ˣ) : 𝔸) := by
          rw [mul_assoc _ (((R.toUnits g)⁻¹ : 𝔸ˣ) : 𝔸), Units.inv_mul, mul_one]
      _ = H * ((R.toUnits g : 𝔸ˣ) : 𝔸) := by rw [he]

theorem isClosed_leviUnits : IsClosed (P.leviUnits : Set 𝔸ˣ) := by
  have he : (P.leviUnits : Set 𝔸ˣ) = (R.toUnits.range : Set 𝔸ˣ) ∩
      ⋂ H ∈ (P.splitPart : Set 𝔸), {u : 𝔸ˣ | (u : 𝔸) * H = H * u} := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact Iff.rfl
  rw [he]
  exact R.isClosed_range.inter (isClosed_biInter fun H _ =>
    isClosed_eq (Units.continuous_val.mul continuous_const)
      (continuous_const.mul Units.continuous_val))

/-- Elements of `Z_G(A)` commute with `q = exp H₀`. -/
theorem commute_regularUnit_val {u : 𝔸ˣ} (hu : u ∈ P.leviUnits) :
    Commute (P.regularUnit : 𝔸) (u : 𝔸) := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [coe_regularUnit]
  exact (hu.2 _ P.regular_mem).symm.exp_left

theorem commute_regularUnit {u : 𝔸ˣ} (hu : u ∈ P.leviUnits) : Commute P.regularUnit u :=
  Units.ext (P.commute_regularUnit_val hu).eq

/-- The exponential of an element of `𝔤` commuting with `𝔞` lies in `Z_G(A)`. -/
theorem expUnit_mem_leviUnits {X : 𝔸} (hX : X ∈ R.lieAlgebra)
    (hc : ∀ H ∈ P.splitPart, Commute X H) : expUnit 𝔸 X ∈ P.leviUnits := by
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  refine ⟨⟨R.exp ⟨X, hX⟩, R.toUnits_exp _⟩, fun H hH => ?_⟩
  rw [coe_expUnit]
  exact (hc H hH).exp_left

/-- The exponential of an element of `𝔞` lies in `Z_G(A)`. -/
theorem expUnit_splitPart_mem_leviUnits {X : 𝔸} (hX : X ∈ P.splitPart) :
    expUnit 𝔸 X ∈ P.leviUnits :=
  P.expUnit_mem_leviUnits (P.splitPart_le hX) fun H hH => P.commute X hX H hH

/-! ## The contracting subgroup -/

/-- **The contracting subgroup of `q = exp H₀`** in the image of `G`: the `u` with
`q⁻ᵐ u qᵐ → 1`. It contains the image of the nilradical subgroup `N`. -/
def contractUnits : Subgroup 𝔸ˣ :=
  contractionSubgroup R.toUnits.range P.regularUnit

theorem contractUnits_le_range : P.contractUnits ≤ R.toUnits.range :=
  fun _ hp => (mem_contractionSubgroup.mp hp).1

theorem mem_contractUnits_iff_sub_one {u : 𝔸ˣ} :
    u ∈ P.contractUnits ↔ u ∈ R.toUnits.range ∧ (u : 𝔸) - 1 ∈ contractionSpace P.regularUnit :=
  mem_contractionSubgroup_iff_sub_one

theorem isClosed_contractUnits : IsClosed (P.contractUnits : Set 𝔸ˣ) :=
  isClosed_contractionSubgroup R.isClosed_range _

theorem leviUnits_le_normalizer :
    P.leviUnits ≤ Subgroup.normalizer (P.contractUnits : Set 𝔸ˣ) :=
  fun _ hu => mem_normalizer_contractionSubgroup hu.1 (P.commute_regularUnit hu)

/-- Every positive root space is contracted by conjugation by the inverse powers of `q`. -/
theorem nilradical_le_contractionSpace : P.nilradical ≤ contractionSpace P.regularUnit := by
  refine iSup_le fun α => iSup_le fun hα => ?_
  intro Y hY
  have h0 := (Submodule.mem_iInf _).mp (Submodule.mem_inf.mp hY).2 P.regularElement
  rw [LinearMap.mem_ker] at h0
  simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    LinearMap.smul_apply, LinearMap.id_apply] at h0
  exact mem_contractionSpace_expUnit_of_sub_eq_smul (sub_eq_zero.mp h0) hα.2

/-- The exponential of an element of `𝔤` in the contracting subspace lies in the contracting
subgroup. -/
theorem expUnit_mem_contractUnits {Y : 𝔸} (hY : Y ∈ R.lieAlgebra)
    (hW : Y ∈ contractionSpace P.regularUnit) : expUnit 𝔸 Y ∈ P.contractUnits := by
  have h : Y ∈ lieSubmodule (contractionSubgroup R.toUnits.range P.regularUnit)
      (isClosed_contractionSubgroup R.isClosed_range P.regularUnit) := by
    rw [lieSubmodule_contractionSubgroup R.isClosed_range]
    exact Submodule.mem_inf.mpr ⟨hY, hW⟩
  have h1 := (mem_lieSubmodule _).mp h 1
  rw [one_smul] at h1
  exact h1

/-- The image of the nilradical subgroup `N` lies in the contracting subgroup. -/
theorem toUnits_mem_contractUnits_of_mem_nilradicalSubgroup {g : G}
    (hg : g ∈ P.nilradicalSubgroup) : R.toUnits g ∈ P.contractUnits := by
  have h : P.nilradicalSubgroup ≤ P.contractUnits.comap R.toUnits := by
    rw [nilradicalSubgroup, Subgroup.closure_le]
    rintro _ ⟨Y, hY, rfl⟩
    change R.toUnits (R.exp Y) ∈ P.contractUnits
    rw [R.toUnits_exp]
    exact P.expUnit_mem_contractUnits Y.2 (P.nilradical_le_contractionSpace hY)
  exact h hg

/-! ## The product `Z_G(A) N_q` -/

/-- **The group `Z_G(A) N_q`** in `𝔸ˣ`: the subgroup generated by `Z_G(A)` and the contracting
subgroup `N_q`, which contains the image of `N`. -/
def parabolicUnits : Subgroup 𝔸ˣ :=
  P.leviUnits ⊔ P.contractUnits

theorem coe_parabolicUnits :
    (P.parabolicUnits : Set 𝔸ˣ) = (P.leviUnits : Set 𝔸ˣ) * P.contractUnits :=
  Subgroup.coe_mul_of_left_le_normalizer_right _ _ P.leviUnits_le_normalizer

theorem mem_parabolicUnits_iff {u : 𝔸ˣ} :
    u ∈ P.parabolicUnits ↔ ∃ z ∈ P.leviUnits, ∃ n ∈ P.contractUnits, z * n = u := by
  change u ∈ (P.parabolicUnits : Set 𝔸ˣ) ↔ _
  rw [P.coe_parabolicUnits]
  exact Iff.rfl

theorem parabolicUnits_le_range : P.parabolicUnits ≤ R.toUnits.range :=
  sup_le P.leviUnits_le_range P.contractUnits_le_range

theorem leviUnits_le_parabolicUnits : P.leviUnits ≤ P.parabolicUnits :=
  le_sup_left

theorem contractUnits_le_parabolicUnits : P.contractUnits ≤ P.parabolicUnits :=
  le_sup_right

/-- A linear map of `𝔸` fixing the centralizer of `q` and vanishing on the contracting
subspace. The proof takes the projection onto the centralizer along a complement containing the
contracting subspace; the two are disjoint because they are orthogonal for the positive trace
form. -/
theorem exists_leviProjection :
    ∃ π : 𝔸 →ₗ[ℝ] 𝔸, (∀ x : 𝔸, Commute (P.regularUnit : 𝔸) x → π x = x) ∧
      ∀ w ∈ contractionSpace P.regularUnit, π w = 0 := by
  let q := P.regularUnit
  let Z := (Subalgebra.centralizer ℝ {(q : 𝔸)}).toSubmodule
  let W := contractionSpace q
  have hZ (x : 𝔸) : x ∈ Z ↔ Commute (q : 𝔸) x := by
    change x ∈ Subalgebra.centralizer ℝ {(q : 𝔸)} ↔ (q : 𝔸) * x = x * q
    rw [Subalgebra.mem_centralizer_iff]
    simp
  have hd : Disjoint W Z := Submodule.disjoint_def.mpr fun x hx hz => by
    have hb := involutionTraceForm_eq_zero_of_commute R.dagger P.dagger_units_regularUnit
      hx ((hZ x).mp hz)
    by_contra h
    exact (involutionTraceForm_self_pos R.dagger_isPositive h).ne' hb
  obtain ⟨W', hWW', hW'⟩ := hd.exists_isCompl
  exact ⟨Z.projection W' hW'.symm,
    fun x hx => Submodule.projection_apply_of_mem_left _ ((hZ x).mpr hx),
    fun w hw => Submodule.projection_apply_of_mem_right _ (hWW' hw)⟩

/-- The chosen linear map `π₀` of `exists_leviProjection`: it fixes the centralizer of `q` and
kills the contracting subspace. -/
def leviProjection : 𝔸 →ₗ[ℝ] 𝔸 :=
  Classical.choose P.exists_leviProjection

theorem leviProjection_of_commute {x : 𝔸} (hx : Commute (P.regularUnit : 𝔸) x) :
    P.leviProjection x = x :=
  (Classical.choose_spec P.exists_leviProjection).1 x hx

theorem leviProjection_of_mem_contractionSpace {w : 𝔸} (hw : w ∈ contractionSpace P.regularUnit) :
    P.leviProjection w = 0 :=
  (Classical.choose_spec P.exists_leviProjection).2 w hw

theorem mul_sub_left_mem_contractionSpace {z n : 𝔸ˣ} (hz : z ∈ P.leviUnits)
    (hn : n ∈ P.contractUnits) :
    ((z * n : 𝔸ˣ) : 𝔸) - z ∈ contractionSpace P.regularUnit := by
  have hw := (P.mem_contractUnits_iff_sub_one.mp hn).2
  simpa only [Units.val_mul, mul_sub, mul_one] using
    mul_mem_contractionSpace_of_commute hw (P.commute_regularUnit_val hz)

theorem mul_inv_sub_inv_mem_contractionSpace {z n : 𝔸ˣ} (hz : z ∈ P.leviUnits)
    (hn : n ∈ P.contractUnits) :
    (((z * n)⁻¹ : 𝔸ˣ) : 𝔸) - ((z⁻¹ : 𝔸ˣ) : 𝔸) ∈ contractionSpace P.regularUnit := by
  have hw := (P.mem_contractUnits_iff_sub_one.mp (P.contractUnits.inv_mem hn)).2
  simpa only [mul_inv_rev, Units.val_mul, sub_mul, one_mul] using
    mem_contractionSpace_mul_of_commute hw (P.commute_regularUnit_val (P.leviUnits.inv_mem hz))

/-- `π₀ (z n) = z`. -/
theorem leviProjection_mul {z n : 𝔸ˣ} (hz : z ∈ P.leviUnits) (hn : n ∈ P.contractUnits) :
    P.leviProjection ((z * n : 𝔸ˣ) : 𝔸) = z := by
  have hw := P.leviProjection_of_mem_contractionSpace (P.mul_sub_left_mem_contractionSpace hz hn)
  rwa [map_sub, P.leviProjection_of_commute (P.commute_regularUnit_val hz), sub_eq_zero] at hw

/-- `π₀ ((z n)⁻¹) = z⁻¹`. -/
theorem leviProjection_mul_inv {z n : 𝔸ˣ} (hz : z ∈ P.leviUnits) (hn : n ∈ P.contractUnits) :
    P.leviProjection (((z * n)⁻¹ : 𝔸ˣ) : 𝔸) = ((z⁻¹ : 𝔸ˣ) : 𝔸) := by
  have hw := P.leviProjection_of_mem_contractionSpace
    (P.mul_inv_sub_inv_mem_contractionSpace hz hn)
  rwa [map_sub, P.leviProjection_of_commute
    (P.commute_regularUnit_val (P.leviUnits.inv_mem hz)), sub_eq_zero] at hw

/-- `Z_G(A) ∩ N_q = 1`. -/
theorem disjoint_leviUnits_contractUnits : Disjoint P.leviUnits P.contractUnits := by
  rw [Subgroup.disjoint_def]
  intro u hz hn
  have h := P.leviProjection_mul hz (P.contractUnits.one_mem)
  have h' := P.leviProjection_mul (P.leviUnits.one_mem) hn
  rw [mul_one] at h
  rw [one_mul, Units.val_one] at h'
  exact Units.ext (h.symm.trans h')

/-- The decomposition `p = z n` is unique. -/
theorem eq_of_mul_eq_mul {z z' n n' : 𝔸ˣ} (hz : z ∈ P.leviUnits) (hz' : z' ∈ P.leviUnits)
    (hn : n ∈ P.contractUnits) (hn' : n' ∈ P.contractUnits) (h : z * n = z' * n') :
    z = z' ∧ n = n' := by
  have h1 : z = z' := Units.ext (by
    rw [← P.leviProjection_mul hz hn, ← P.leviProjection_mul hz' hn', h])
  subst h1
  exact ⟨rfl, mul_left_cancel h⟩

/-- `Z_G(A) N_q` is closed: the linear map `π₀` recovers `z` and `z⁻¹` from `z n` and `(z n)⁻¹`. -/
theorem isClosed_parabolicUnits : IsClosed (P.parabolicUnits : Set 𝔸ˣ) := by
  let L := R.toUnits.range
  let W := contractionSpace P.regularUnit
  let π := P.leviProjection
  let F : 𝔸ˣ → 𝔸 × 𝔸ᵐᵒᵖ :=
    fun u => (π (u : 𝔸), MulOpposite.op (π ((u⁻¹ : 𝔸ˣ) : 𝔸)))
  let D := Units.embedProduct 𝔸 '' (P.leviUnits : Set 𝔸ˣ)
  have hcont := π.continuous_of_finiteDimensional.comp Units.continuous_val
  have hF : Continuous F :=
    hcont.prodMk (MulOpposite.continuous_op.comp (hcont.comp continuous_inv))
  have hD : IsClosed D :=
    Units.isClosedEmbedding_embedProduct.isClosedMap _ P.isClosed_leviUnits
  have he : (P.parabolicUnits : Set 𝔸ˣ) =
      ((L : Set 𝔸ˣ) ∩ (fun u : 𝔸ˣ => (u : 𝔸) - π (u : 𝔸)) ⁻¹' (W : Set 𝔸)) ∩ F ⁻¹' D := by
    rw [P.coe_parabolicUnits]
    ext u
    constructor
    · rintro ⟨p, hp, r, hr, rfl⟩
      have hpu := P.leviProjection_mul hp hr
      have hpui := P.leviProjection_mul_inv hp hr
      refine ⟨⟨L.mul_mem (P.leviUnits_le_range hp) (P.contractUnits_le_range hr), ?_⟩,
        p, hp, ?_⟩
      · change ((p * r : 𝔸ˣ) : 𝔸) - π ((p * r : 𝔸ˣ) : 𝔸) ∈ W
        rw [hpu]
        exact P.mul_sub_left_mem_contractionSpace hp hr
      · change ((p : 𝔸), MulOpposite.op ((p⁻¹ : 𝔸ˣ) : 𝔸)) = F (p * r)
        simp only [F, π, hpu, hpui]
    · rintro ⟨⟨hu, hw⟩, p, hp, hpF⟩
      have hpv : (p : 𝔸) = π (u : 𝔸) := congrArg Prod.fst hpF
      have hw' : (u : 𝔸) - (p : 𝔸) ∈ W := by rw [hpv]; exact hw
      refine ⟨p, hp, p⁻¹ * u, P.mem_contractUnits_iff_sub_one.mpr
        ⟨L.mul_mem (L.inv_mem (P.leviUnits_le_range hp)) hu, ?_⟩, by simp⟩
      simpa only [Units.val_mul, mul_sub, Units.inv_mul] using
        mul_mem_contractionSpace_of_commute hw'
          (P.commute_regularUnit_val (P.leviUnits.inv_mem hp))
  rw [he]
  exact (R.isClosed_range.inter (W.closed_of_finiteDimensional.preimage
    (Units.continuous_val.sub hcont))).inter (hD.preimage hF)

/-- **`K ∩ Z_G(A) N_q ⊆ Z_G(A)`**: if `z n` is `†`-unitary, then `z n - z` is a contracting vector
orthogonal to itself for the positive trace form. -/
theorem mem_leviUnits_of_mem_compact {u : 𝔸ˣ} (hu : u ∈ P.parabolicUnits)
    (hK : u ∈ R.compactToUnits.range) : u ∈ P.leviUnits := by
  obtain ⟨p, hp, r, hr, rfl⟩ := P.mem_parabolicUnits_iff.mp hu
  let q := P.regularUnit
  let w := ((p * r : 𝔸ˣ) : 𝔸) - (p : 𝔸)
  let w' := (((p * r)⁻¹ : 𝔸ˣ) : 𝔸) - ((p⁻¹ : 𝔸ˣ) : 𝔸)
  have hw : w ∈ contractionSpace q := P.mul_sub_left_mem_contractionSpace hp hr
  have hw' : w' ∈ contractionSpace q := P.mul_inv_sub_inv_mem_contractionSpace hp hr
  have hdag := (R.mem_compactToUnits_range_iff.mp hK).2
  have he : w = (R.dagger ((p⁻¹ : 𝔸ˣ) : 𝔸) - (p : 𝔸)) + R.dagger w' := by
    have he' : R.dagger ((((p * r)⁻¹ : 𝔸ˣ) : 𝔸)) = ((p * r : 𝔸ˣ) : 𝔸) := by
      rw [← hdag, R.dagger.apply_apply]
    change _ = _ + R.dagger ((((p * r)⁻¹ : 𝔸ˣ) : 𝔸) - ((p⁻¹ : 𝔸ˣ) : 𝔸))
    rw [R.dagger.linear.map_sub, he']
    dsimp only [w]
    abel
  have hc := P.commute_regularUnit_val (P.leviUnits.inv_mem hp)
  have hcd : Commute (q : 𝔸) (R.dagger ((p⁻¹ : 𝔸ˣ) : 𝔸)) := by
    have h := congrArg R.dagger hc.eq
    rw [R.dagger.apply_mul, R.dagger.apply_mul, P.dagger_coe_regularUnit] at h
    exact h.symm
  let B := involutionTraceForm R.dagger
  have hq := P.dagger_units_regularUnit
  have hb : B w w = 0 := by
    calc
      B w w = B w ((R.dagger ((p⁻¹ : 𝔸ˣ) : 𝔸) - (p : 𝔸)) + R.dagger w') := congrArg (B w) he
      _ = 0 := by
        simp only [map_add, map_sub, B, involutionTraceForm_eq_zero_of_commute R.dagger hq hw hcd,
          involutionTraceForm_eq_zero_of_commute R.dagger hq hw (P.commute_regularUnit_val hp),
          involutionTraceForm_eq_zero_of_contraction R.dagger hq hw hw', sub_zero, add_zero]
  have hw0 : w = 0 := by
    by_contra h
    exact (involutionTraceForm_self_pos R.dagger_isPositive h).ne' hb
  have hpr : p * r = p := Units.ext (sub_eq_zero.mp hw0)
  rw [hpr]
  exact hp

/-! ## The homomorphism `Z_G(A) N_q → Z_G(A)` -/

theorem leviProjection_mul_eq {u : 𝔸ˣ} (hu : u ∈ P.parabolicUnits) :
    P.leviProjection (u : 𝔸) * P.leviProjection ((u⁻¹ : 𝔸ˣ) : 𝔸) = 1 ∧
      P.leviProjection ((u⁻¹ : 𝔸ˣ) : 𝔸) * P.leviProjection (u : 𝔸) = 1 := by
  obtain ⟨z, hz, n, hn, rfl⟩ := P.mem_parabolicUnits_iff.mp hu
  rw [P.leviProjection_mul hz hn, P.leviProjection_mul_inv hz hn]
  exact ⟨Units.mul_inv z, Units.inv_mul z⟩

/-- The `Z_G(A)`-component of an element `z n` of `Z_G(A) N_q`, as a unit. -/
def leviPartUnit (u : P.parabolicUnits) : 𝔸ˣ where
  val := P.leviProjection ((u : 𝔸ˣ) : 𝔸)
  inv := P.leviProjection (((u : 𝔸ˣ)⁻¹ : 𝔸ˣ) : 𝔸)
  val_inv := (P.leviProjection_mul_eq u.2).1
  inv_val := (P.leviProjection_mul_eq u.2).2

theorem leviPartUnit_eq {u : P.parabolicUnits} {z n : 𝔸ˣ} (hz : z ∈ P.leviUnits)
    (hn : n ∈ P.contractUnits) (h : z * n = u) : P.leviPartUnit u = z :=
  Units.ext (by
    change P.leviProjection ((u : 𝔸ˣ) : 𝔸) = z
    rw [← h]
    exact P.leviProjection_mul hz hn)

theorem leviPartUnit_mem (u : P.parabolicUnits) : P.leviPartUnit u ∈ P.leviUnits := by
  obtain ⟨z, hz, n, hn, h⟩ := P.mem_parabolicUnits_iff.mp u.2
  rw [P.leviPartUnit_eq hz hn h]
  exact hz

theorem leviPartUnit_inv_mul_mem (u : P.parabolicUnits) :
    (P.leviPartUnit u)⁻¹ * u ∈ P.contractUnits := by
  obtain ⟨z, hz, n, hn, h⟩ := P.mem_parabolicUnits_iff.mp u.2
  rw [P.leviPartUnit_eq hz hn h, ← h, inv_mul_cancel_left]
  exact hn

theorem continuous_leviPartUnit : Continuous P.leviPartUnit := by
  have hc := P.leviProjection.continuous_of_finiteDimensional
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact hc.comp (Units.continuous_val.comp continuous_subtype_val)
  · exact hc.comp (Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val))

/-- **The homomorphism `z n ↦ z`** from `Z_G(A) N_q` onto `Z_G(A)`. -/
def leviPart : P.parabolicUnits →* P.leviUnits where
  toFun u := ⟨P.leviPartUnit u, P.leviPartUnit_mem u⟩
  map_one' := Subtype.ext (P.leviPartUnit_eq P.leviUnits.one_mem P.contractUnits.one_mem
    (by simp))
  map_mul' u w := by
    obtain ⟨z, hz, n, hn, hu⟩ := P.mem_parabolicUnits_iff.mp u.2
    obtain ⟨z', hz', n', hn', hw⟩ := P.mem_parabolicUnits_iff.mp w.2
    apply Subtype.ext
    change P.leviPartUnit (u * w) = P.leviPartUnit u * P.leviPartUnit w
    rw [P.leviPartUnit_eq hz hn hu, P.leviPartUnit_eq hz' hn' hw]
    have hconj : z'⁻¹ * n * z' ∈ P.contractUnits := by
      have h := (Subgroup.mem_normalizer_iff.mp
        (P.leviUnits_le_normalizer (P.leviUnits.inv_mem hz')) n).mp hn
      simpa only [inv_inv] using h
    refine P.leviPartUnit_eq (P.leviUnits.mul_mem hz hz')
      (P.contractUnits.mul_mem hconj hn') ?_
    rw [Subgroup.coe_mul, ← hu, ← hw]
    group

@[simp] theorem coe_leviPart (u : P.parabolicUnits) :
    ((P.leviPart u : P.leviUnits) : 𝔸ˣ) = P.leviPartUnit u :=
  rfl

theorem continuous_leviPart : Continuous P.leviPart :=
  P.continuous_leviPartUnit.subtype_mk _

end ParabolicPair

end Langlands.RealReductive

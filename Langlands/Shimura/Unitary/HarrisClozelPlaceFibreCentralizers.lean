import Langlands.Shimura.Unitary.HarrisClozelUnitaryFibreCoset
import Langlands.JacquetLanglands.RegularDivisionCentralizer
import Langlands.Algebra.BaseChangeCentralizerUnits

/-! # Centralizers on a regular twisted norm fibre at a place of `ℚ`

Let `a ∈ Aˣ` be unitary for the involution of the CM datum `D`, with separable reduced
characteristic polynomial. At a place `v` of `ℚ`, the twisted centralizer in `G_ℚ(ℚ_v)` of any
point `y` with `y θ_v(y) = 1 ⊗ a` consists of the `θ_v`-fixed points commuting with `1 ⊗ a`.
If `y'` is a point of the rational unitary group `G₀(ℚ_v)` whose image in `G_ℚ(ℚ_v)` is
`g⁻¹ (1 ⊗ a) g`, conjugation by `g` is an isomorphism of topological groups from the twisted
centralizer of `y` onto the centralizer of `y'`. The arguments are group-theoretic; the only
input from the algebra is that the units of `ℚ_v ⊗_ℚ A` commuting with `1 ⊗ a` commute with
each other. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory AlgebraicGeometry Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula Langlands.CentralSimple
open Langlands.JacquetLanglands
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section Group

variable {G : Type*} [Group G] (θ : G →* G) (p : G)

/-- **Twisted centralizers on a fibre.** Let `θ` be an involutive endomorphism of `G` fixing
`p`, and suppose that the elements commuting with `p` commute with each other. If
`y θ(y) = p`, the twisted centralizer of `y` consists of the `θ`-fixed elements commuting
with `p`. -/
theorem mem_twistedCentralizer_iff_of_centralizer_comm (hθ : ∀ c, θ (θ c) = c) (hp : θ p = p)
    (hC : ∀ c d : G, Commute c p → Commute d p → Commute c d) {y : G} (hy : y * θ y = p)
    (c : G) : c ∈ twistedCentralizer θ y ↔ θ c = c ∧ Commute c p := by
  have h1 : θ y * y = p := by
    have h := congrArg θ hy
    rwa [map_mul, hθ, hp] at h
  have hyp : Commute y p := by
    change y * p = p * y
    calc y * p = y * (θ y * y) := by rw [h1]
      _ = (y * θ y) * y := by group
      _ = p * y := by rw [hy]
  rw [mem_twistedCentralizer]
  constructor
  · intro h
    have hcp : Commute c p := by
      have hN : c⁻¹ * p * c = p := by
        have h2 := congrArg (fun z => z * θ z) h
        simp only [map_mul, map_inv, hθ] at h2
        calc c⁻¹ * p * c = c⁻¹ * (y * θ y) * c := by rw [hy]
          _ = c⁻¹ * y * θ c * ((θ c)⁻¹ * θ y * c) := by group
          _ = y * θ y := h2
          _ = p := hy
      change c * p = p * c
      calc c * p = c * (c⁻¹ * p * c) := by rw [hN]
        _ = p * c := by group
    refine ⟨?_, hcp⟩
    have hyc : y * c⁻¹ = c⁻¹ * y := (hC y c hyp hcp).inv_right.eq
    rw [← hyc, mul_assoc, mul_eq_left, inv_mul_eq_one] at h
    exact h.symm
  · rintro ⟨hθc, hcp⟩
    have hyc : y * c = c * y := (hC y c hyp hcp).eq
    rw [hθc, mul_assoc, hyc, ← mul_assoc, inv_mul_cancel, one_mul]

variable {H : Type*} [Group H] (j : H →* G)

/-- An element `g` conjugating `p` into the `θ`-fixed points satisfies: `g θ(g)⁻¹` commutes
with `p`. -/
theorem commute_mul_inv_twist_of_conj (hp : θ p = p) (g : G)
    (hfix : θ (g⁻¹ * p * g) = g⁻¹ * p * g) : Commute (g * (θ g)⁻¹) p := by
  rw [map_mul, map_mul, map_inv, hp] at hfix
  change g * (θ g)⁻¹ * p = p * (g * (θ g)⁻¹)
  calc g * (θ g)⁻¹ * p = g * ((θ g)⁻¹ * p * θ g) * (θ g)⁻¹ := by group
    _ = g * (g⁻¹ * p * g) * (θ g)⁻¹ := by rw [hfix]
    _ = p * (g * (θ g)⁻¹) := by group

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]

section ConjEquiv

variable {θ p j} (hθ : ∀ c, θ (θ c) = c) (hp : θ p = p)
  (hC : ∀ c d : G, Commute c p → Commute d p → Commute c d) {y : G} (hy : y * θ y = p)
  (hj : IsEmbedding j) (hrange : ∀ c, θ c = c → ∃ u, j u = c) (hjθ : ∀ u, θ (j u) = j u)
  {y' : H} {g : G} (hy' : j y' = g⁻¹ * p * g)

include hθ hp hC hy hrange hjθ hy' in
private theorem exists_conj_eq (c : twistedCentralizer θ y) : ∃ u, j u = g⁻¹ * (c : G) * g := by
  obtain ⟨hθc, hcp⟩ := (mem_twistedCentralizer_iff_of_centralizer_comm θ p hθ hp hC hy c).mp c.2
  have hw := commute_mul_inv_twist_of_conj θ p hp g (by rw [← hy', hjθ])
  have hcw : (c : G) * (g * (θ g)⁻¹) = g * (θ g)⁻¹ * c := (hC _ _ hcp hw).eq
  refine hrange _ ?_
  rw [map_mul, map_mul, map_inv, hθc]
  calc (θ g)⁻¹ * (c : G) * θ g = g⁻¹ * ((g * (θ g)⁻¹) * c) * θ g := by group
    _ = g⁻¹ * (c * (g * (θ g)⁻¹)) * θ g := by rw [hcw]
    _ = g⁻¹ * c * g := by group

include hθ hp hC hy hj hrange hjθ hy' in
private theorem conj_choose_mem (c : twistedCentralizer θ y) :
    (exists_conj_eq hθ hp hC hy hrange hjθ hy' c).choose ∈
      twistedCentralizer (MonoidHom.id H) y' := by
  have hcp := ((mem_twistedCentralizer_iff_of_centralizer_comm θ p hθ hp hC hy c).mp c.2).2
  have hu := (exists_conj_eq hθ hp hC hy hrange hjθ hy' c).choose_spec
  rw [mem_twistedCentralizer, MonoidHom.id_apply]
  apply hj.injective
  rw [map_mul, map_mul, map_inv, hu, hy']
  have hcp' : (c : G)⁻¹ * p * c = p := by
    rw [mul_assoc, ← hcp.eq, ← mul_assoc, inv_mul_cancel, one_mul]
  calc (g⁻¹ * (c : G) * g)⁻¹ * (g⁻¹ * p * g) * (g⁻¹ * c * g) =
      g⁻¹ * ((c : G)⁻¹ * p * c) * g := by group
    _ = g⁻¹ * p * g := by rw [hcp']

include hθ hp hC hy hjθ hy' in
private theorem conj_inv_mem (u : twistedCentralizer (MonoidHom.id H) y') :
    g * j u * g⁻¹ ∈ twistedCentralizer θ y := by
  have hu : j u * (g⁻¹ * p * g) = g⁻¹ * p * g * j u := by
    have h := congrArg j (show (u : H)⁻¹ * y' * u = y' from u.2)
    rw [map_mul, map_mul, map_inv, hy'] at h
    calc j u * (g⁻¹ * p * g) = j u * ((j u)⁻¹ * (g⁻¹ * p * g) * j u) := by rw [h]
      _ = g⁻¹ * p * g * j u := by group
  have hcp : Commute (g * j u * g⁻¹) p := by
    change g * j u * g⁻¹ * p = p * (g * j u * g⁻¹)
    calc g * j u * g⁻¹ * p = g * (j u * (g⁻¹ * p * g)) * g⁻¹ := by group
      _ = g * (g⁻¹ * p * g * j u) * g⁻¹ := by rw [hu]
      _ = p * (g * j u * g⁻¹) := by group
  have hw := commute_mul_inv_twist_of_conj θ p hp g (by rw [← hy', hjθ])
  have hcw : (g * j u * g⁻¹) * (g * (θ g)⁻¹) = g * (θ g)⁻¹ * (g * j u * g⁻¹) :=
    (hC _ _ hcp hw).eq
  rw [mem_twistedCentralizer_iff_of_centralizer_comm θ p hθ hp hC hy]
  refine ⟨?_, hcp⟩
  rw [map_mul, map_mul, map_inv, hjθ]
  calc θ g * j u * (θ g)⁻¹ =
      (g * (θ g)⁻¹)⁻¹ * ((g * j u * g⁻¹) * (g * (θ g)⁻¹)) := by group
    _ = (g * (θ g)⁻¹)⁻¹ * (g * (θ g)⁻¹ * (g * j u * g⁻¹)) := by rw [hcw]
    _ = g * j u * g⁻¹ := by group

include hθ hp hC hy hj hrange hjθ hy' in
/-- **Conjugation of fibre centralizers.** Under the hypotheses of
`mem_twistedCentralizer_iff_of_centralizer_comm`, let `j : H → G` be an embedding of topological
groups whose image is the set of `θ`-fixed points, and let `y' ∈ H` with `j y' = g⁻¹ p g`.
Then `c ↦ j⁻¹ (g⁻¹ c g)` is an isomorphism of topological groups from the twisted centralizer
of `y` onto the centralizer of `y'`. -/
def fibreCentralizerConjEquiv :
    twistedCentralizer θ y ≃ₜ* twistedCentralizer (MonoidHom.id H) y' where
  toFun c := ⟨(exists_conj_eq hθ hp hC hy hrange hjθ hy' c).choose,
    conj_choose_mem hθ hp hC hy hj hrange hjθ hy' c⟩
  invFun u := ⟨g * j u * g⁻¹, conj_inv_mem hθ hp hC hy hjθ hy' u⟩
  left_inv c := by
    apply Subtype.ext
    change g * j (exists_conj_eq hθ hp hC hy hrange hjθ hy' c).choose * g⁻¹ = c
    rw [(exists_conj_eq hθ hp hC hy hrange hjθ hy' c).choose_spec]
    group
  right_inv u := by
    apply Subtype.ext
    apply hj.injective
    change j (exists_conj_eq hθ hp hC hy hrange hjθ hy'
      ⟨g * j u * g⁻¹, conj_inv_mem hθ hp hC hy hjθ hy' u⟩).choose = j u
    rw [(exists_conj_eq hθ hp hC hy hrange hjθ hy' _).choose_spec]
    group
  map_mul' c d := by
    apply Subtype.ext
    apply hj.injective
    change j (exists_conj_eq hθ hp hC hy hrange hjθ hy' (c * d)).choose =
      j ((exists_conj_eq hθ hp hC hy hrange hjθ hy' c).choose *
        (exists_conj_eq hθ hp hC hy hrange hjθ hy' d).choose)
    rw [map_mul, (exists_conj_eq hθ hp hC hy hrange hjθ hy' _).choose_spec,
      (exists_conj_eq hθ hp hC hy hrange hjθ hy' _).choose_spec,
      (exists_conj_eq hθ hp hC hy hrange hjθ hy' _).choose_spec, Subgroup.coe_mul]
    group
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (hj.continuous_iff).mpr
    have h : (j ∘ fun c : twistedCentralizer θ y =>
        (exists_conj_eq hθ hp hC hy hrange hjθ hy' c).choose) =
        fun c : twistedCentralizer θ y => g⁻¹ * (c : G) * g :=
      funext fun c => (exists_conj_eq hθ hp hC hy hrange hjθ hy' c).choose_spec
    rw [h]
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul (hj.continuous.comp continuous_subtype_val)).mul
      continuous_const

include hθ hp hC hy hj hrange hjθ hy' in
/-- The image under `j` of the correspondent of `c` is `g⁻¹ c g`. -/
theorem fibreCentralizerConjEquiv_apply (c : twistedCentralizer θ y) :
    j (fibreCentralizerConjEquiv hθ hp hC hy hj hrange hjθ hy' c : H) = g⁻¹ * (c : G) * g :=
  (exists_conj_eq hθ hp hC hy hrange hjθ hy' c).choose_spec

include hθ hp hC hy hj hrange hjθ hy' in
/-- The inverse correspondence is `u ↦ g j(u) g⁻¹`. -/
theorem fibreCentralizerConjEquiv_symm_apply (u : twistedCentralizer (MonoidHom.id H) y') :
    ((fibreCentralizerConjEquiv hθ hp hC hy hj hrange hjθ hy').symm u : G) = g * j u * g⁻¹ :=
  rfl

end ConjEquiv

end Group

section Algebra

/-- Over a flat scalar extension, the units commuting with the extension `1 ⊗ a` of a unit
whose centralizer is commutative commute with each other. -/
theorem commute_of_commute_extendUnit {k : Type*} [CommRing k] {B : Type*} [Ring B]
    [Algebra k B] (a : Bˣ) (hB : ∀ x y : B, Commute x a → Commute y a → Commute x y)
    (R : Type*) [CommRing R] [Algebra k R] [Module.Flat k R] (x y : (R ⊗[k] B)ˣ)
    (hx : Commute x (extendUnit R a)) (hy : Commute y (extendUnit R a)) : Commute x y := by
  let e := baseChangeElementCentralizerUnits (F := k) R a
  obtain ⟨x', hx'⟩ := e.surjective ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr hx.eq⟩
  obtain ⟨y', hy'⟩ := e.surjective ⟨y, Subgroup.mem_centralizer_singleton_iff.mpr hy.eq⟩
  have hC : ∀ c d : Subalgebra.centralizer k {a.val}, c * d = d * c := by
    intro c d
    apply Subtype.ext
    have hc : Commute (c : B) a := by
      have := (Subalgebra.mem_centralizer_iff k).mp c.2 a.val (Set.mem_singleton _)
      exact this.symm
    have hd : Commute (d : B) a := by
      have := (Subalgebra.mem_centralizer_iff k).mp d.2 a.val (Set.mem_singleton _)
      exact this.symm
    exact (hB _ _ hc hd).eq
  have hcomm : ∀ u w : R ⊗[k] Subalgebra.centralizer k {a.val}, u * w = w * u := by
    intro u w
    induction u using TensorProduct.inductionOn with
    | tmul r c =>
      induction w using TensorProduct.inductionOn with
      | tmul r' d =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_comm r r', hC c d]
      | add w w' hw hw' => rw [mul_add, add_mul, hw, hw']
    | add u u' hu hu' => rw [add_mul, mul_add, hu, hu']
  have h' : Commute x' y' := Units.ext (hcomm _ _)
  have h'' := h'.map ((Subgroup.subtype _).comp e.toMonoidHom)
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom, hx', hy'] at h''
  exact h''

variable {F A : Type} [Field F] [DivisionRing A] [Algebra F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]

/-- In a central division algebra, the elements commuting with a regular unit commute with
each other. -/
theorem commute_of_commute_regular {a : Aˣ} (hreg : JacquetLanglands.IsRegular F A a)
    (x y : A) (hx : Commute x a) (hy : Commute y a) : Commute x y := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact Commute.zero_left y
  by_cases hy0 : y = 0
  · rw [hy0]; exact Commute.zero_right x
  let x' : divisionCentralizer a := ⟨Units.mk0 x hx0, by
    rw [divisionCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact (Commute.units_of_val hx).eq⟩
  let y' : divisionCentralizer a := ⟨Units.mk0 y hy0, by
    rw [divisionCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact (Commute.units_of_val hy).eq⟩
  exact congrArg (fun z : divisionCentralizer a => z.val.val)
    (divisionCentralizer_mul_comm F A hreg x' y')

end Algebra

section Places

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme

/-- The local twist of `G_ℚ(ℚ_v)` is an involution. -/
theorem divisionRationalLocalTwist_twist (v : Place ℚ) (c : PlaceGroupPoints ℚ GQ v) :
    divisionRationalLocalTwist D v (divisionRationalLocalTwist D v c) = c := by
  apply (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).injective
  rw [affinePointsEquiv_divisionRationalLocalTwist, affinePointsEquiv_divisionRationalLocalTwist]
  exact (D.rationalInvolution.baseChange (placeCompletion ℚ v)).inverseUnits.left_inv _

/-- The local twist fixes the point with coordinates `1 ⊗ a` for a unitary `a`. -/
theorem divisionRationalLocalTwist_localPoint {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (v : Place ℚ) :
    divisionRationalLocalTwist D v (divisionRationalLocalPoint D v a) =
      divisionRationalLocalPoint D v a := by
  apply (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).injective
  rw [affinePointsEquiv_divisionRationalLocalTwist, affinePointsEquiv_divisionRationalLocalPoint]
  apply Units.ext
  have ha' : D.involution ((a⁻¹ : Aˣ) : A) = a := by
    have h : a = D.involution.units a⁻¹ := ha
    exact (congrArg Units.val h).symm
  change (D.rationalInvolution.baseChange (placeCompletion ℚ v))
      ((1 : placeCompletion ℚ v) ⊗ₜ[ℚ] ((a⁻¹ : Aˣ) : A)) = (1 : placeCompletion ℚ v) ⊗ₜ[ℚ] (a : A)
  rw [AlgebraInvolution.baseChange_tmul]
  exact congrArg _ ha'

/-- The points of `G_ℚ(ℚ_v)` commuting with the point with coordinates `1 ⊗ a`, for a regular
unit `a`, commute with each other. -/
theorem commute_of_commute_divisionRationalLocalPoint {a : Aˣ}
    (hreg : JacquetLanglands.IsRegular F A a) (v : Place ℚ) (c d : PlaceGroupPoints ℚ GQ v)
    (hc : Commute c (divisionRationalLocalPoint D v a))
    (hd : Commute d (divisionRationalLocalPoint D v a)) : Commute c d := by
  have hc' := hc.map
    (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).toMonoidHom
  have hd' := hd.map
    (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).toMonoidHom
  simp only [MulEquiv.coe_toMonoidHom, affinePointsEquiv_divisionRationalLocalPoint] at hc' hd'
  have h := commute_of_commute_extendUnit (k := ℚ) a (commute_of_commute_regular hreg)
    (placeCompletion ℚ v) _ _ hc' hd'
  have h' := h.map
    (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).symm.toMonoidHom
  rwa [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply] at h'

/-- **The twisted centralizer on a regular unitary fibre at a place.** Let `a ∈ Aˣ` be unitary
and regular. If `y ∈ G_ℚ(ℚ_v)` satisfies `y θ_v(y) = 1 ⊗ a`, the twisted centralizer of `y`
consists of the `θ_v`-fixed points commuting with `1 ⊗ a`. -/
theorem mem_twistedCentralizer_divisionRationalLocalTwist_iff {a : Aˣ}
    (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a) (v : Place ℚ)
    {y : PlaceGroupPoints ℚ GQ v}
    (hy : y * divisionRationalLocalTwist D v y = divisionRationalLocalPoint D v a)
    (c : PlaceGroupPoints ℚ GQ v) :
    c ∈ twistedCentralizer (divisionRationalLocalTwist D v) y ↔
      divisionRationalLocalTwist D v c = c ∧ Commute c (divisionRationalLocalPoint D v a) :=
  mem_twistedCentralizer_iff_of_centralizer_comm _ _ (divisionRationalLocalTwist_twist D v)
    (divisionRationalLocalTwist_localPoint D ha v)
    (commute_of_commute_divisionRationalLocalPoint D hreg v) hy c

/-- The points of `G_ℚ(ℚ_v)` fixed by the local twist are the images of points of `G₀(ℚ_v)`. -/
theorem exists_unitaryDivisionInclusion_eq_of_twist (v : Place ℚ) (c : PlaceGroupPoints ℚ GQ v)
    (hc : divisionRationalLocalTwist D v c = c) :
    ∃ u : PlaceGroupPoints ℚ G₀ v,
      (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v) u = c := by
  set ψ := FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)
  have hmem : ψ c ∈ (D.rationalInvolution.baseChange (placeCompletion ℚ v)).unitary := by
    have h := congrArg ψ hc
    rw [affinePointsEquiv_divisionRationalLocalTwist] at h
    exact h.symm
  refine ⟨(D.rationalUnitaryAffinePointsEquiv (placeCompletion ℚ v)).symm ⟨ψ c, hmem⟩, ?_⟩
  apply ψ.injective
  rw [affinePointsEquiv_unitaryDivisionInclusion, MulEquiv.apply_symm_apply]

/-- The images of points of `G₀(ℚ_v)` are fixed by the local twist. -/
theorem divisionRationalLocalTwist_unitaryDivisionInclusion (v : Place ℚ)
    (u : PlaceGroupPoints ℚ G₀ v) :
    divisionRationalLocalTwist D v
        ((G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v) u) =
      (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v) u := by
  apply (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ v)).injective
  rw [affinePointsEquiv_divisionRationalLocalTwist, affinePointsEquiv_unitaryDivisionInclusion]
  exact ((D.rationalUnitaryAffinePointsEquiv (placeCompletion ℚ v) u).2).symm

/-- **The local centralizer correspondence.** Let `a ∈ Aˣ` be unitary and regular, `y ∈ G_ℚ(ℚ_v)`
with `y θ_v(y) = 1 ⊗ a`, and `y' ∈ G₀(ℚ_v)` whose image in `G_ℚ(ℚ_v)` is `g⁻¹ (1 ⊗ a) g`.
Conjugation by `g` identifies the twisted centralizer of `y` in `G_ℚ(ℚ_v)` with the centralizer
of `y'` in `G₀(ℚ_v)`, as topological groups. -/
def placeFibreCentralizerEquiv {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) (v : Place ℚ) {y : PlaceGroupPoints ℚ GQ v}
    (hy : y * divisionRationalLocalTwist D v y = divisionRationalLocalPoint D v a)
    {y' : PlaceGroupPoints ℚ G₀ v} {g : PlaceGroupPoints ℚ GQ v}
    (hy' : (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v) y' =
      g⁻¹ * divisionRationalLocalPoint D v a * g) :
    twistedCentralizer (divisionRationalLocalTwist D v) y ≃ₜ*
      twistedCentralizer (MonoidHom.id (PlaceGroupPoints ℚ G₀ v)) y' :=
  fibreCentralizerConjEquiv (divisionRationalLocalTwist_twist D v)
    (divisionRationalLocalTwist_localPoint D ha v)
    (commute_of_commute_divisionRationalLocalPoint D hreg v) hy
    ((G₀).isClosedEmbedding_affinePointsTarget GQ (placeCompletion ℚ v)
      (unitaryDivisionInclusion D)).isEmbedding
    (exists_unitaryDivisionInclusion_eq_of_twist D v)
    (divisionRationalLocalTwist_unitaryDivisionInclusion D v) hy'

/-- The image in `G_ℚ(ℚ_v)` of the correspondent of `c` is `g⁻¹ c g`. -/
theorem placeFibreCentralizerEquiv_apply {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) (v : Place ℚ) {y : PlaceGroupPoints ℚ GQ v}
    (hy : y * divisionRationalLocalTwist D v y = divisionRationalLocalPoint D v a)
    {y' : PlaceGroupPoints ℚ G₀ v} {g : PlaceGroupPoints ℚ GQ v}
    (hy' : (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v) y' =
      g⁻¹ * divisionRationalLocalPoint D v a * g)
    (c : twistedCentralizer (divisionRationalLocalTwist D v) y) :
    (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ v)
        (placeFibreCentralizerEquiv D ha hreg v hy hy' c : PlaceGroupPoints ℚ G₀ v) =
      g⁻¹ * (c : PlaceGroupPoints ℚ GQ v) * g :=
  fibreCentralizerConjEquiv_apply _ _ _ _ _ _ _ _ c

end Places

end Langlands.Shimura.HarrisClozel

import Langlands.JacquetLanglands.DivisionMatchingTori
import Langlands.BaseChange.OrdinaryWeylHaarLocalPushforwards
import Langlands.JacquetLanglands.RegularDivisionCentralizer

/-! # The division-side Weyl map for a matching elliptic torus -/

noncomputable section

namespace Langlands.JacquetLanglands

open BaseChange QuotientIntegration TraceFormula Set
open _root_.Topology

universe u

section Fibers

variable {G S : Type u} [Group G]

private theorem quotient_eq_of_conjugates_eq (a : G) (x y : G)
    (h : x⁻¹ * a * x = y⁻¹ * a * y) :
    leftQuotientMap (Subgroup.centralizer {a}) x =
      leftQuotientMap (Subgroup.centralizer {a}) y := by
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  rw [Subgroup.mem_centralizer_singleton_iff]
  calc
    (y * x⁻¹) * a = y * (x⁻¹ * a * x) * x⁻¹ := by group
    _ = y * (y⁻¹ * a * y) * x⁻¹ := by rw [h]
    _ = a * (y * x⁻¹) := by group

private def orbitFiberParamEquiv {H : Subgroup G} (a : S → G)
    (p : LeftQuotient H × S → G)
    (hp : ∀ x t, p (leftQuotientMap H x, t) = x⁻¹ * a t * x)
    (hcent : ∀ t, H = Subgroup.centralizer {a t}) (y : G) :
    {z // p z = y} ≃ {t : S // ∃ x : G, x⁻¹ * a t * x = y} := by
  let π (z : {z // p z = y}) : {t : S // ∃ x : G, x⁻¹ * a t * x = y} :=
    ⟨z.val.2, by
      obtain ⟨x, hx⟩ : ∃ x, leftQuotientMap H x = z.val.1 := Quotient.exists_rep _
      exact ⟨x, (hp x z.val.2).symm.trans (hx ▸ z.property)⟩⟩
  refine Equiv.ofBijective π ⟨?_, ?_⟩
  · rintro ⟨⟨q, t⟩, hq⟩ ⟨⟨q', t'⟩, hq'⟩ h
    have ht : t = t' := congrArg Subtype.val h
    subst t'
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    obtain ⟨x, rfl⟩ : ∃ x, leftQuotientMap H x = q := Quotient.exists_rep _
    obtain ⟨x', rfl⟩ : ∃ x', leftQuotientMap H x' = q' := Quotient.exists_rep _
    rw [hp] at hq hq'
    change leftQuotientMap H x = leftQuotientMap H x'
    rw [hcent t]
    exact quotient_eq_of_conjugates_eq (a t) x x' (hq.trans hq'.symm)
  · rintro ⟨t, x, hx⟩
    exact ⟨⟨(leftQuotientMap H x, t), (hp x t).trans hx⟩, rfl⟩

end Fibers

variable {F D : Type u} [Field F] [TopologicalSpace F]
  [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] {n : ℕ}

/-- The centralizer isomorphism and its correspondence on the regular points
of a split rational torus. -/
structure DivisionWeylTorusMatch (T : WeylTorus F n) where
  unit : Dˣ
  equiv : T.val ≃ₜ* divisionCentralizer unit
  corresponds (t : T.regularPoints) : Corresponds F D t.val.val (equiv t.val).val
  centralizer_eq (t : T.regularPoints) :
    divisionCentralizer (equiv t.val).val = divisionCentralizer unit

namespace DivisionWeylTorusMatch

variable {T : WeylTorus F n} (M : DivisionWeylTorusMatch (D := D) T)

theorem commute (a b : divisionCentralizer M.unit) : a * b = b * a := by
  apply M.equiv.symm.injective
  rw [map_mul, map_mul]
  exact T.val_mul_comm _ _

/-- The division-side orbit map uses the regular points of the split torus
as its parameter space. -/
def orbit : LeftQuotient (divisionCentralizer M.unit) × T.regularPoints → Dˣ :=
  fun (q, t) => descend (divisionCentralizer M.unit)
    (fun x => x⁻¹ * (M.equiv t.val).val * x) (fun k x => by
      have hk : k.val ∈ divisionCentralizer (M.equiv t.val).val :=
        (M.centralizer_eq t).symm ▸ k.property
      exact twistedConj_left_mul (MonoidHom.id Dˣ) (M.equiv t.val).val ⟨k.val, hk⟩ x) q

@[simp] theorem orbit_mk (x : Dˣ) (t : T.regularPoints) :
    M.orbit (leftQuotientMap (divisionCentralizer M.unit) x, t) =
      x⁻¹ * (M.equiv t.val).val * x := rfl

theorem continuous_orbit [IsTopologicalGroup Dˣ] : Continuous M.orbit := by
  have hq := (leftQuotient_isOpenQuotientMap (divisionCentralizer M.unit)).prodMap
    (IsOpenQuotientMap.id (X := T.regularPoints))
  apply hq.continuous_comp_iff.mp
  change Continuous (fun p : Dˣ × T.regularPoints =>
    p.1⁻¹ * (M.equiv p.2.val).val * p.1)
  exact (continuous_fst.inv.mul (continuous_subtype_val.comp
    (M.equiv.continuous.comp (continuous_subtype_val.comp continuous_snd)))).mul continuous_fst

/-- An element in a division Weyl image corresponds to the split torus parameter
of any of its preimages. -/
theorem exists_corresponds_of_mem_range {z : Dˣ} (hz : z ∈ range M.orbit) :
    ∃ g ∈ range T.ordinaryOrbitMap, Corresponds F D g z := by
  obtain ⟨⟨q, t⟩, rfl⟩ := hz
  refine ⟨t.val.val, ⟨(leftQuotientMap T.val 1, t), ?_⟩, ?_⟩
  · rw [T.ordinaryOrbitMap_mk, inv_one, one_mul, mul_one]
  induction q using Quotient.inductionOn with
  | h x =>
    change Corresponds F D t.val.val (x⁻¹ * (M.equiv t.val).val * x)
    obtain ⟨h₁, h₂, h₃⟩ := M.corresponds t
    unfold IsRegular at h₂
    exact ⟨h₁, by unfold IsRegular; rw [reducedCharpoly_unit_conj F D]; exact h₂,
      h₃.trans (reducedCharpoly_unit_conj F D x _).symm⟩

include M in
theorem isRegularElliptic_of_mem_range {g : GeneralLinear n F}
    (hg : g ∈ range T.ordinaryOrbitMap) : IsRegularElliptic g := by
  obtain ⟨⟨q, t⟩, rfl⟩ := hg
  induction q using Quotient.inductionOn with
  | h x =>
    exact (isRegularElliptic_conj_iff x t.val.val).2 (M.corresponds t).1

private def orbitFibersEquiv {g : GeneralLinear n F} {z : Dˣ} (hc : Corresponds F D g z) :
    {p // T.ordinaryOrbitMap p = g} ≃ {p // M.orbit p = z} := by
  let e := orbitFiberParamEquiv (fun t : T.regularPoints => t.val.val) T.ordinaryOrbitMap
    T.ordinaryOrbitMap_mk (fun t => (T.glCentralizer_eq_of_regularPoint t).symm.trans
      (glCentralizer_eq_centralizer t.val.val)) g
  let e' := orbitFiberParamEquiv (fun t : T.regularPoints => (M.equiv t.val).val) M.orbit
    M.orbit_mk (fun t => (M.centralizer_eq t).symm.trans
      (divisionCentralizer_eq_centralizer _)) z
  refine e.trans ((Equiv.subtypeEquivRight fun t => ?_).trans e'.symm)
  constructor
  · rintro ⟨x, hx⟩
    have h := (M.corresponds t).2.2.symm.trans
      ((charpoly_conj x t.val.val).symm.trans (congrArg (fun g : GeneralLinear n F => g.val.charpoly)
        hx |>.trans hc.2.2))
    exact exists_divisionConj_of_regular_coefficients_eq F D (M.corresponds t).2.1
      ((divisionCoefficients_eq_iff F D).mpr h)
  · rintro ⟨x, hx⟩
    have h := (M.corresponds t).2.2.trans
      ((reducedCharpoly_unit_conj F D x (M.equiv t.val).val).symm.trans
        ((congrArg (fun z : Dˣ => CentralSimple.reducedCharpoly F D z.val) hx).trans hc.2.2.symm))
    obtain ⟨y, hy⟩ := matrixConj_of_squarefree_charpoly_eq t.val.val.val g.val
      (show t.val.val.val.charpoly.Separable from t.property).squarefree h
    exact ⟨y⁻¹, Units.ext (by simpa only [inv_inv, Units.val_mul] using hy)⟩

/-- The two torus images match under characteristic-polynomial correspondence. -/
theorem mem_range_iff {g : GeneralLinear n F} {z : Dˣ} (hc : Corresponds F D g z) :
    g ∈ range T.ordinaryOrbitMap ↔ z ∈ range M.orbit := by
  let e := M.orbitFibersEquiv hc
  exact ⟨fun ⟨p, hp⟩ => ⟨(e ⟨p, hp⟩).val, (e ⟨p, hp⟩).property⟩,
    fun ⟨p, hp⟩ => ⟨(e.symm ⟨p, hp⟩).val, (e.symm ⟨p, hp⟩).property⟩⟩

/-- The division-side multiplicity equals the split rational Weyl order. -/
theorem natCard_orbitFiber {z : Dˣ} (hz : z ∈ range M.orbit) :
    Nat.card {p // M.orbit p = z} = Nat.card T.RationalWeylGroup := by
  obtain ⟨g, hg, hc⟩ := M.exists_corresponds_of_mem_range hz
  exact (Nat.card_congr (M.orbitFibersEquiv hc).symm).trans (T.natCard_ordinaryOrbitFiber hg)

end DivisionWeylTorusMatch

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsModuleTopology F D]

/-- A regular elliptic representative and its matching division unit give the
division-side Weyl map for its split centralizer torus. -/
theorem nonempty_divisionWeylTorusMatch (T : WeylTorus F n)
    {g : GeneralLinear n F} {z : Dˣ} (hT : glCentralizer g = T.val)
    (h : Corresponds F D g z) : Nonempty (DivisionWeylTorusMatch (D := D) T) := by
  obtain ⟨e, -, he⟩ := exists_divisionCentralizerEquiv h
  obtain ⟨U, hU⟩ := T
  dsimp at hT
  subst U
  exact ⟨⟨z, e, fun t => (he t.val t.property).1, fun t => (he t.val t.property).2⟩⟩

end Langlands.JacquetLanglands

import Langlands.BaseChange.Unitary.SimilitudeChartGroup
import Langlands.TraceFormula.SimpleTraceGeometricExpansionSum

/-! # Twisted classes inside a subgroup cut out by a multiplier

Let `ν : G →* A` be a homomorphism to a commutative group, `C ≤ A` and
`J = ν⁻¹(C)`. For a point `x` of `J` and a twist `τ`, the `J`-classes of the
twisted conjugates `g⁻¹ x τ(g)` lying in `J` are indexed by the multipliers `ν(g)`
modulo `ν(T) · (ν(G) ∩ C)`, where `T` is the twisted centralizer of `x`. This
module proves this indexing, the comparison of centralizers in `J` and in `G`,
and the existence of finite families of class representatives built from
finitely many classes, from subgroups and from products.
-/

noncomputable section

set_option autoImplicit false

open Langlands.TraceFormula Langlands.Shimura.KottwitzLocal

namespace Langlands.BaseChange.Unitary

section Indexing

variable {G A : Type*} [Group G] [CommGroup A]

/-- The multiplier of a twisted conjugate. -/
theorem map_twistedConj (ν : G →* A) (τ : G →* G) (g x : G) :
    ν (twistedConj τ g x) = ν x * (ν (τ g) / ν g) := by
  rw [twistedConj_apply, map_mul, map_mul, map_inv, div_eq_mul_inv]
  ac_rfl

/-- Two twisted conjugates of `x` are conjugate under `J = ν⁻¹(C)` exactly when the
quotient of the multipliers of the conjugators lies in `ν(T) · (ν(G) ∩ C)`. -/
theorem isTwistedConjugate_comap_iff (ν : G →* A) (C : Subgroup A) (τ : G →* G)
    (x g h : G) :
    IsTwistedConjugate (C.comap ν) τ (twistedConj τ g x) (twistedConj τ h x) ↔
      ν h / ν g ∈ (twistedCentralizer τ x).map ν ⊔ (ν.range ⊓ C) := by
  constructor
  · rintro ⟨j, hj, hjx⟩
    have hgj : twistedConj τ (g * j) x = twistedConj τ h x := by
      rw [← twistedConj_mul]
      exact hjx
    have ht : g * j * h⁻¹ ∈ twistedCentralizer τ x := by
      change (g * j * h⁻¹)⁻¹ * x * τ (g * j * h⁻¹) = x
      simp only [twistedConj_apply] at hgj
      calc (g * j * h⁻¹)⁻¹ * x * τ (g * j * h⁻¹)
          = h * ((g * j)⁻¹ * x * τ (g * j)) * (τ h)⁻¹ := by
            simp only [map_mul, map_inv]
            group
        _ = h * (h⁻¹ * x * τ h) * (τ h)⁻¹ := by rw [hgj]
        _ = x := by group
    have hq : ν h / ν g = ν j * ν (g * j * h⁻¹)⁻¹ := by
      rw [map_inv, map_mul, map_mul, map_inv, mul_inv_rev, inv_inv, mul_inv_rev,
        mul_left_comm (ν j), mul_inv_cancel_left, div_eq_mul_inv]
    rw [hq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right ⟨⟨j, rfl⟩, hj⟩)
      (Subgroup.mem_sup_left ⟨_, inv_mem ht, rfl⟩)
  · intro hmem
    obtain ⟨a, ⟨t, ht, rfl⟩, b, ⟨⟨j, rfl⟩, hjC⟩, hab⟩ := Subgroup.mem_sup.mp hmem
    refine ⟨g⁻¹ * t⁻¹ * h, ?_, ?_⟩
    · change ν (g⁻¹ * t⁻¹ * h) ∈ C
      have hj : ν (g⁻¹ * t⁻¹ * h) = ν j := by
        have hab' : ν j = ν h / ν g / ν t := by
          rw [← hab]
          simp only [mul_div_cancel_left]
        rw [hab']
        simp only [map_mul, map_inv, div_eq_mul_inv]
        ac_rfl
      rw [hj]
      exact hjC
    · change twistedConj τ (g⁻¹ * t⁻¹ * h) (twistedConj τ g x) = twistedConj τ h x
      rw [twistedConj_mul, show g * (g⁻¹ * t⁻¹ * h) = t⁻¹ * h by group,
        ← twistedConj_mul]
      congr 1
      exact (twistedCentralizer τ x).inv_mem ht

/-- The indexing of chart classes by multipliers, from the finiteness of the
multiplier quotient and the membership criterion. -/
theorem chartClassIndexing_of_finite (ν : G →* A) (C B' : Subgroup A) (τ : G →* G)
    (x : C.comap ν) (hB : B' ≤ ν.range)
    (hden : (twistedCentralizer τ x.val).map ν ⊔ (ν.range ⊓ C) ≤ B')
    (hfin : Finite (B' ⧸ ((twistedCentralizer τ x.val).map ν ⊔ (ν.range ⊓ C)).subgroupOf B'))
    (hmem : ∀ g, twistedConj τ g x.val ∈ C.comap ν ↔ ν g ∈ B') :
    ChartClassIndexing ν C B' τ x :=
  ⟨hB, hden, hfin, hmem, fun g h _ _ => isTwistedConjugate_comap_iff ν C τ x.val g h⟩

/-- Ordinary conjugates of a point of `ν⁻¹(C)` stay in `ν⁻¹(C)`. -/
theorem twistedConj_id_mem_comap (ν : G →* A) (C : Subgroup A) (x : C.comap ν) (g : G) :
    twistedConj (MonoidHom.id G) g x.val ∈ C.comap ν := by
  change ν (twistedConj (MonoidHom.id G) g x.val) ∈ C
  rw [map_twistedConj, MonoidHom.id_apply, div_self', mul_one]
  exact x.property

/-- If the multiplier intertwines the twist with an automorphism `s` of `A`, a twisted
conjugate stays in `ν⁻¹(C)` exactly when the coboundary `s(ν g) / ν g` lies in
`ν(G) ∩ C`. -/
theorem twistedConj_mem_comap_iff (ν : G →* A) (C : Subgroup A) (τ : G →* G) (s : A →* A)
    (hs : ∀ g, ν (τ g) = s (ν g)) (x : C.comap ν) (g : G) :
    twistedConj τ g x.val ∈ C.comap ν ↔
      ν g ∈ ν.range ⊓ (ν.range ⊓ C).comap (s / MonoidHom.id A) := by
  change ν (twistedConj τ g x.val) ∈ C ↔ _
  have hx : ν x.val ∈ C := x.property
  rw [map_twistedConj, Subgroup.mul_mem_cancel_left _ hx]
  constructor
  · intro h
    refine ⟨⟨g, rfl⟩, ⟨⟨τ g * g⁻¹, ?_⟩, ?_⟩⟩
    · simp [hs, div_eq_mul_inv]
    · simpa [hs] using h
  · rintro ⟨-, -, h⟩
    simpa [hs] using h

end Indexing

section Centralizers

variable {G : Type*} [Group G]

/-- Membership of `J` in a twisted class over `J`, for a twist of `J` restricting a twist
of `G`. -/
theorem isTwistedConjugate_top_subgroup_iff (J : Subgroup G) (τ : G →* G) (τJ : J →* J)
    (hτ : ∀ j, (τJ j).val = τ j.val) (a b : J) :
    IsTwistedConjugate ⊤ τJ a b ↔ IsTwistedConjugate J τ a.val b.val := by
  constructor
  · rintro ⟨j, -, hj⟩
    refine ⟨j.val, j.property, ?_⟩
    rw [← hτ]
    exact congrArg Subtype.val hj
  · rintro ⟨j, hj, he⟩
    refine ⟨⟨j, hj⟩, Subgroup.mem_top _, Subtype.ext ?_⟩
    change j⁻¹ * a.val * (τJ ⟨j, hj⟩).val = b.val
    rw [hτ]
    exact he

/-- The twisted centralizer in `J` is the intersection with `J` of the twisted centralizer
in `G`. -/
theorem twistedCentralizer_subgroup (J : Subgroup G) (τ : G →* G) (τJ : J →* J)
    (hτ : ∀ j, (τJ j).val = τ j.val) (x : J) :
    twistedCentralizer τJ x = (twistedCentralizer τ x.val).comap J.subtype := by
  ext j
  change j⁻¹ * x * τJ j = x ↔ j.val⁻¹ * x.val * τ j.val = x.val
  rw [Subtype.ext_iff]
  simp [hτ]

end Centralizers

section Representatives

variable {G : Type*} [Group G]

/-- Twisted conjugacy under the whole group, as an equivalence relation. -/
def twistedConjugacySetoid (τ : G →* G) : Setoid G where
  r := IsTwistedConjugate ⊤ τ
  iseqv := ⟨IsTwistedConjugate.refl ⊤ τ, IsTwistedConjugate.symm, IsTwistedConjugate.trans⟩

/-- A finite subset of `X` meeting the class of every point of `X` yields a finite family of
class representatives of `X`. -/
theorem nonempty_conjugacyRepresentatives_of_finite (τ : G →* G) (X S : Set G)
    (hS : S.Finite) (hSX : S ⊆ X) (hcov : ∀ x ∈ X, ∃ s ∈ S, IsTwistedConjugate ⊤ τ s x) :
    Nonempty (ConjugacyRepresentatives τ X) := by
  classical
  let r := twistedConjugacySetoid τ
  let Q : Set (Quotient r) := Quotient.mk r '' S
  have hQ : Q.Finite := hS.image _
  have : Finite Q := hQ.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  have hrep : ∀ q : Q, ∃ s ∈ S, Quotient.mk r s = q.val := fun q => q.property
  choose rep hrepS hrepq using hrep
  refine ⟨⟨m, fun i => ⟨rep (e.symm i), hSX (hrepS _)⟩, ?_, ?_⟩⟩
  · intro x
    obtain ⟨s, hs, hsx⟩ := hcov x.val x.property
    let q : Q := ⟨Quotient.mk r s, s, hs, rfl⟩
    refine ⟨e q, ?_⟩
    have h1 : Quotient.mk r (rep (e.symm (e q))) = Quotient.mk r s := by
      rw [e.symm_apply_apply]
      exact hrepq q
    exact IsTwistedConjugate.trans (Quotient.exact h1) hsx
  · intro i k hik
    apply e.symm.injective
    apply Subtype.ext
    rw [← hrepq, ← hrepq]
    exact Quotient.sound hik

/-- Class representatives in each factor give class representatives of the product of the
sets, for a componentwise twist. -/
theorem nonempty_conjugacyRepresentatives_pi {ι : Type*} [Finite ι] {H : ι → Type*}
    [∀ i, Group (H i)] (τ : ∀ i, H i →* H i) (τP : (∀ i, H i) →* ∀ i, H i)
    (hτ : ∀ g i, τP g i = τ i (g i)) (Y : ∀ i, Set (H i))
    (hY : ∀ i, Nonempty (ConjugacyRepresentatives (τ i) (Y i))) :
    Nonempty (ConjugacyRepresentatives τP {y | ∀ i, y i ∈ Y i}) := by
  classical
  let R : ∀ i, ConjugacyRepresentatives (τ i) (Y i) := fun i => (hY i).some
  let S : Set (∀ i, H i) :=
    Set.range fun k : (∀ i, Fin (R i).count) => fun i => ((R i).rep (k i) : H i)
  apply nonempty_conjugacyRepresentatives_of_finite _ _ S (Set.finite_range _)
  · rintro _ ⟨k, rfl⟩ i
    exact ((R i).rep (k i)).property
  · intro y hy
    have h : ∀ i, ∃ k, IsTwistedConjugate ⊤ (τ i) ((R i).rep k : H i) (y i) :=
      fun i => (R i).covers ⟨y i, hy i⟩
    choose k g _ hgy using h
    refine ⟨_, ⟨k, rfl⟩, g, Subgroup.mem_top _, ?_⟩
    funext i
    simp only [Pi.mul_apply, Pi.inv_apply, hτ]
    exact hgy i

/-- Around one point `x₀` of a chart set `X` stable under the twisted conjugations that stay
in the chart, finitely many points of `X` represent the chart classes of all points of `X`
in the ambient class of `x₀`. -/
theorem exists_finite_chartClasses {A : Type*} [CommGroup A] (ν : G →* A) (C B' : Subgroup A)
    (τ : G →* G) (τJ : C.comap ν →* C.comap ν) (hτ : ∀ j, (τJ j).val = τ j.val)
    (X : Set (C.comap ν)) (x₀ : C.comap ν)
    (hX : ∀ g (h : twistedConj τ g x₀.val ∈ C.comap ν), (⟨_, h⟩ : C.comap ν) ∈ X)
    (hidx : ChartClassIndexing ν C B' τ x₀) :
    ∃ S : Set (C.comap ν), S.Finite ∧ S ⊆ X ∧ ∀ x : C.comap ν,
      IsTwistedConjugate ⊤ τ x₀.val x.val → ∃ s ∈ S, IsTwistedConjugate ⊤ τJ s x := by
  classical
  obtain ⟨hB, -, hfin, hmem, hclass⟩ := hidx
  set D := (twistedCentralizer τ x₀.val).map ν ⊔ (ν.range ⊓ C) with hD
  have hpre : ∀ q : B' ⧸ D.subgroupOf B', ∃ g : G, ∃ hg : ν g ∈ B',
      (QuotientGroup.mk ⟨ν g, hg⟩ : B' ⧸ D.subgroupOf B') = q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H b =>
      obtain ⟨g, hg⟩ := hB b.property
      exact ⟨g, hg ▸ b.property, congrArg _ (Subtype.ext hg)⟩
  choose g hgB hgq using hpre
  let s : B' ⧸ D.subgroupOf B' → C.comap ν :=
    fun q => ⟨twistedConj τ (g q) x₀.val, (hmem (g q)).mpr (hgB q)⟩
  refine ⟨Set.range s, Set.finite_range s, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact hX _ _
  · rintro x ⟨k, -, hk⟩
    have hkJ : twistedConj τ k x₀.val ∈ C.comap ν := by
      change k⁻¹ * x₀.val * τ k ∈ C.comap ν
      rw [hk]
      exact x.property
    have hkB : ν k ∈ B' := (hmem k).mp hkJ
    let q : B' ⧸ D.subgroupOf B' := QuotientGroup.mk ⟨ν k, hkB⟩
    refine ⟨s q, ⟨q, rfl⟩, ?_⟩
    rw [isTwistedConjugate_top_subgroup_iff _ τ τJ hτ]
    have hq : ν k / ν (g q) ∈ D := by
      have h := hgq q
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
      simpa [div_eq_mul_inv, mul_comm] using h
    have hc := (hclass (g q) k (hgB q) hkB).mpr hq
    change IsTwistedConjugate _ τ (twistedConj τ (g q) x₀.val) x.val
    rw [← hk]
    exact hc

/-- Finitely many ambient classes of a chart set, each with finitely many chart classes by
the multiplier indexing, give a finite family of chart class representatives. -/
theorem nonempty_conjugacyRepresentatives_comap {A : Type*} [CommGroup A] (ν : G →* A)
    (C : Subgroup A) (τ : G →* G) (τJ : C.comap ν →* C.comap ν)
    (hτ : ∀ j, (τJ j).val = τ j.val) (B' : C.comap ν → Subgroup A)
    (X : Set (C.comap ν)) (Y : Set G)
    (hY : Nonempty (ConjugacyRepresentatives τ Y)) (hXY : ∀ x ∈ X, x.val ∈ Y)
    (hX : ∀ x ∈ X, ∀ g (h : twistedConj τ g x.val ∈ C.comap ν), (⟨_, h⟩ : C.comap ν) ∈ X)
    (hidx : ∀ x ∈ X, ChartClassIndexing ν C (B' x) τ x) :
    Nonempty (ConjugacyRepresentatives τJ X) := by
  classical
  obtain ⟨R⟩ := hY
  have hloc : ∀ i : Fin R.count, ∃ S : Set (C.comap ν), S.Finite ∧ S ⊆ X ∧
      ∀ x ∈ X, IsTwistedConjugate ⊤ τ (R.rep i : G) x.val →
        ∃ s ∈ S, IsTwistedConjugate ⊤ τJ s x := by
    intro i
    by_cases h : ∃ x₀ ∈ X, IsTwistedConjugate ⊤ τ (R.rep i : G) x₀.val
    · obtain ⟨x₀, hx₀, hi⟩ := h
      obtain ⟨S, hS, hSX, hcov⟩ := exists_finite_chartClasses ν C (B' x₀) τ τJ hτ X x₀
        (hX x₀ hx₀) (hidx x₀ hx₀)
      exact ⟨S, hS, hSX, fun x _ hx => hcov x (IsTwistedConjugate.trans (IsTwistedConjugate.symm hi) hx)⟩
    · exact ⟨∅, Set.finite_empty, Set.empty_subset _, fun x hx hix => (h ⟨x, hx, hix⟩).elim⟩
  choose S hS hSX hcov using hloc
  apply nonempty_conjugacyRepresentatives_of_finite τJ X (⋃ i, S i) (Set.finite_iUnion hS)
    (Set.iUnion_subset hSX)
  intro x hx
  obtain ⟨i, hi⟩ := R.covers ⟨x.val, hXY x hx⟩
  obtain ⟨s, hs, hsx⟩ := hcov i x hx hi
  exact ⟨s, Set.mem_iUnion.mpr ⟨i, hs⟩, hsx⟩

end Representatives

end Langlands.BaseChange.Unitary

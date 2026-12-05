import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Group

/-!
# Central extensions from commuting groups of permutations

Let `A` be a commutative group acting freely on a set `S` whose orbits are the fibres of a
map `p : S → G` to a group. Suppose a group `L` of permutations of `S` commutes with `A`,
covers left translations of `G` through `p`, contains `A`, and commutes elementwise with a
group `R` of permutations that is transitive on `S`. Then `L` acts freely on `S`: an element
of `L` is determined by its value at any one point. (If `L` is also transitive, as in
Matsumoto's application, it acts simply transitively; this file does not use that.) The map
sending `l ∈ L` to the left translation it covers is a homomorphism onto its image with
kernel `A`, which is central. This is the device of Matsumoto, *Sur les sous-groupes
arithmétiques des groupes semi-simples déployés*, §6 (printed p. 40) and §7 (printed
pp. 43–46).
-/

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

universe uS uG uA

variable {S : Type uS} {G : Type uG} {A : Type uA} [Group G] [CommGroup A] [MulAction A S]

/-- The data of the device: the fibres of `p` are the free `A`-orbits. -/
structure FibreData (p : S → G) : Prop where
  map_smul : ∀ (a : A) (s : S), p (a • s) = p s
  exists_smul : ∀ s s' : S, p s = p s' → ∃ a : A, a • s = s'
  eq_one_of_smul_eq : ∀ (a : A) (s : S), a • s = s → a = 1

/-- The permutations of `S` that commute with `A` and cover a left translation of `G`. -/
def coveringPerms (p : S → G) : Subgroup (Equiv.Perm S) where
  carrier := {e | (∀ (a : A) (s : S), e (a • s) = a • e s) ∧ ∃ g : G, ∀ s, p (e s) = g * p s}
  one_mem' := ⟨fun _ _ => rfl, 1, fun _ => by simp⟩
  mul_mem' := by
    rintro e e' ⟨he, g, hg⟩ ⟨he', g', hg'⟩
    refine ⟨fun a s => ?_, g * g', fun s => ?_⟩
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, he', he]
    · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hg, hg', mul_assoc]
  inv_mem' := by
    rintro e ⟨he, g, hg⟩
    refine ⟨fun a s => ?_, g⁻¹, fun s => ?_⟩
    · apply e.injective
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, he]
    · have := hg (e⁻¹ s)
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
      simp only [Equiv.Perm.coe_inv]
      rw [this]
      group

variable {p : S → G}

theorem coveringPerms_smul {e : Equiv.Perm S} (he : e ∈ coveringPerms (A := A) p) (a : A)
    (s : S) : e (a • s) = a • e s :=
  he.1 a s

/-- The translation covered by an element of `coveringPerms`, read off at a base point. -/
noncomputable def coveredTranslation (s₀ : S) : coveringPerms (A := A) p →* G where
  toFun e := p ((e : Equiv.Perm S) s₀) * (p s₀)⁻¹
  map_one' := by simp
  map_mul' := by
    rintro ⟨e, he, g, hg⟩ ⟨e', he', g', hg'⟩
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, hg, hg']
    group

theorem coveredTranslation_spec (s₀ : S) (e : coveringPerms (A := A) p) (s : S) :
    p ((e : Equiv.Perm S) s) = coveredTranslation s₀ e * p s := by
  obtain ⟨e, he, g, hg⟩ := e
  simp only [coveredTranslation, MonoidHom.coe_mk, OneHom.coe_mk, hg]
  group

/-- The permutation of `S` given by `a ∈ A`. -/
def smulPerm (a : A) : Equiv.Perm S := MulAction.toPerm a

@[simp] theorem smulPerm_apply (a : A) (s : S) : smulPerm a s = a • s := rfl

/-- The homomorphism `A → Perm S`. -/
def smulPermHom : A →* Equiv.Perm S := MulAction.toPermHom A S

@[simp] theorem smulPermHom_apply (a : A) : smulPermHom a = smulPerm (S := S) a := rfl

theorem smulPerm_mem_coveringPerms (hp : FibreData (A := A) p) (a : A) :
    smulPerm (S := S) a ∈ coveringPerms (A := A) p :=
  ⟨fun b s => by simp [smul_comm a b], 1, fun s => by simp [hp.map_smul]⟩

section Device

/-- Generators that commute pairwise generate commuting subgroups. -/
theorem commute_closure {M : Type*} [Group M] {s t : Set M}
    (h : ∀ x ∈ s, ∀ y ∈ t, x * y = y * x) :
    ∀ l ∈ Subgroup.closure s, ∀ r ∈ Subgroup.closure t, l * r = r * l := by
  have h1 : Subgroup.closure s ≤ Subgroup.centralizer t := by
    rw [Subgroup.closure_le]
    intro x hx
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro y hy
    exact (h x hx y hy).symm
  have h2 : Subgroup.closure t ≤ Subgroup.centralizer (Subgroup.closure s : Set M) := by
    rw [Subgroup.closure_le]
    intro y hy
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro x hx
    exact (Subgroup.mem_centralizer_iff.1 (h1 hx) y hy).symm
  intro l hl r hr
  exact Subgroup.mem_centralizer_iff.1 (h2 hr) l hl

/-- A permutation commuting with a transitive group and fixing one point is the identity. -/
theorem eq_one_of_commute_of_fixes (R : Subgroup (Equiv.Perm S)) {e : Equiv.Perm S}
    (hcomm : ∀ r ∈ R, e * r = r * e) (htrans : ∀ s s' : S, ∃ r ∈ R, r s = s') {s₀ : S}
    (hfix : e s₀ = s₀) : e = 1 := by
  ext s
  obtain ⟨r, hr, rfl⟩ := htrans s₀ s
  have h := congrArg (fun f : Equiv.Perm S => f s₀) (hcomm r hr)
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfix] at h
  simpa using h

variable (L R : Subgroup (Equiv.Perm S))

/-- A permutation commuting with a transitive group and fixing one point is the identity. -/
theorem eq_one_of_fixes (hcomm : ∀ l ∈ L, ∀ r ∈ R, l * r = r * l)
    (htrans : ∀ s s' : S, ∃ r ∈ R, r s = s') {l : Equiv.Perm S} (hl : l ∈ L) {s₀ : S}
    (hfix : l s₀ = s₀) : l = 1 := by
  ext s
  obtain ⟨r, hr, rfl⟩ := htrans s₀ s
  have h := congrArg (fun e : Equiv.Perm S => e s₀) (hcomm l hl r hr)
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfix] at h
  simpa using h

/-- Freeness of `L`: two elements of `L` agreeing at one point are equal. -/
theorem eq_of_apply_eq (hcomm : ∀ l ∈ L, ∀ r ∈ R, l * r = r * l)
    (htrans : ∀ s s' : S, ∃ r ∈ R, r s = s') {l l' : Equiv.Perm S} (hl : l ∈ L) (hl' : l' ∈ L)
    {s₀ : S} (h : l s₀ = l' s₀) : l = l' := by
  have h1 : l'⁻¹ * l = 1 :=
    eq_one_of_fixes L R hcomm htrans (L.mul_mem (L.inv_mem hl') hl) (s₀ := s₀) (by
      simp [Equiv.Perm.coe_mul, h])
  calc l = l' * (l'⁻¹ * l) := by group
    _ = l' := by rw [h1, mul_one]

end Device

section Extension

variable (hp : FibreData (A := A) p) (L R : Subgroup (Equiv.Perm S))
  (hLcov : L ≤ coveringPerms (A := A) p) (hA : ∀ a : A, smulPerm (S := S) a ∈ L)

/-- The inclusion of `A` into `L`. -/
def inclusionHom : A →* L :=
  (smulPermHom (S := S)).codRestrict L hA

@[simp] theorem coe_inclusionHom_apply (a : A) :
    ((inclusionHom L hA a : L) : Equiv.Perm S) = smulPerm a := rfl

/-- The projection of `L` to `G`: the left translation covered by an element. -/
noncomputable def projectionHom (s₀ : S) : L →* G :=
  (coveredTranslation (A := A) s₀).comp (Subgroup.inclusion hLcov)

theorem projectionHom_spec (s₀ : S) (l : L) (s : S) :
    p ((l : Equiv.Perm S) s) = projectionHom L hLcov s₀ l * p s :=
  coveredTranslation_spec s₀ (Subgroup.inclusion hLcov l) s

include hp in
omit [Group G] in
theorem inclusionHom_injective (s₀ : S) : Function.Injective (inclusionHom L hA) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  have h := congrArg (fun l : L => (l : Equiv.Perm S) s₀) ha
  simp only [coe_inclusionHom_apply, smulPerm_apply, OneMemClass.coe_one,
    Equiv.Perm.coe_one, id_eq] at h
  exact hp.eq_one_of_smul_eq a s₀ h

include hLcov in
theorem inclusionHom_range_le_center : (inclusionHom L hA).range ≤ Subgroup.center L := by
  rintro _ ⟨a, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro l
  apply Subtype.ext
  ext s
  simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
    coe_inclusionHom_apply, smulPerm_apply]
  exact coveringPerms_smul (hLcov l.2) a s

include hp in
theorem projectionHom_ker (hcomm : ∀ l ∈ L, ∀ r ∈ R, l * r = r * l)
    (htrans : ∀ s s' : S, ∃ r ∈ R, r s = s') (s₀ : S) :
    (projectionHom L hLcov s₀).ker = (inclusionHom L hA).range := by
  ext l
  constructor
  · intro hl
    rw [MonoidHom.mem_ker] at hl
    have hfib : p ((l : Equiv.Perm S) s₀) = p s₀ := by
      rw [projectionHom_spec L hLcov s₀ l s₀, hl, one_mul]
    obtain ⟨a, ha⟩ := hp.exists_smul s₀ _ hfib.symm
    refine ⟨a, Subtype.ext ?_⟩
    exact eq_of_apply_eq L R hcomm htrans (hA a) l.2 (s₀ := s₀) (by simpa using ha)
  · rintro ⟨a, rfl⟩
    rw [MonoidHom.mem_ker]
    have h := projectionHom_spec L hLcov s₀ (inclusionHom L hA a) s₀
    simp only [coe_inclusionHom_apply, smulPerm_apply, hp.map_smul] at h
    exact (mul_eq_right.mp h.symm)

end Extension

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

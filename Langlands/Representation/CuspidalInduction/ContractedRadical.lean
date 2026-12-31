import Langlands.Representation.CuspidalInduction.LiftDepthGeometry

/-! Contraction gives a canonical lift independent of the section.
Only equivariant lifts are unique in this argument. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G} {P U : Subgroup G}

def Contracts (P U : Subgroup G) : Prop :=
  (∀ g ∈ P, ∀ u ∈ U, g*u*g⁻¹ ∈ U) ∧
    ∃ g ∈ P, ∀ u : U, Tendsto (fun n : ℕ => g^n * u.val * (g^n)⁻¹) atTop (𝓝 1)

/-- Expanded form of KaplanSzpruch.IsEquivariantLift. -/
def EquivariantLift (q : E →* G) (P U : Subgroup G) (s : U →* E) : Prop :=
  (Continuous s ∧ ∀ a : U, q (s a) = a.val) ∧
    ∀ e : E, q e ∈ P → ∀ a : U,
      ∃ b : U, b.val = q e * a.val * (q e)⁻¹ ∧ s b = e * s a * e⁻¹

theorem contracts_of_joint (norm : ∀ g ∈ P, ∀ u ∈ U, g*u*g⁻¹ ∈ U)
    {g : G} (hg : g ∈ P)
    (lim : ∀ x : U, Tendsto (fun p : ℕ × U => g ^ p.1 * p.2.val * (g ^ p.1)⁻¹)
      (atTop ×ˢ 𝓝 x) (𝓝 1)) : Contracts P U :=
  ⟨norm,g,hg,fun x => (lim x).comp (show Tendsto (fun n : ℕ => (n,x)) atTop
    (atTop ×ˢ 𝓝 x) from tendsto_id.prodMk tendsto_const_nhds)⟩

theorem Contracts.paired [TopologicalSpace T] [MulAction G T]
    (h : Contracts P U) (D : DepthGeometry G T) (x : T) (r : ℝ≥0) :
    SectionAt.Paired (fun y => D.K y r) U := by
  obtain ⟨_,g,_,lim⟩ := h
  have hit (u : U) : ∀ᶠ n : ℕ in atTop, g^n * u.val * (g^n)⁻¹ ∈ D.K x r :=
    (lim u).eventually_mem ((D.isOpen x r).mem_nhds (Subgroup.one_mem _))
  intro a ha b hb
  obtain ⟨n,h₁,h₂⟩ := ((hit ⟨a,ha⟩).and (hit ⟨b,hb⟩)).exists
  have m := D.conj (g^n) ((g^n)⁻¹ • x) r
  rw [smul_inv_smul] at m
  exact ⟨_,(m _).mpr h₁,(m _).mpr h₂⟩

variable [IsTopologicalGroup E] [T2Space E]

theorem Contracts.unique (h : Contracts P U) (ext : Extension q)
    {s t : U →* E} (hs : EquivariantLift q P U s) (ht : EquivariantLift q P U t) :
    s = t := by
  let _ : Finite q.ker := ext.finite
  let d : U → q.ker := fun u => ⟨s u * (t u)⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,hs.1.2,ht.1.2,mul_inv_cancel]⟩
  have hd : Continuous d := (hs.1.1.mul ht.1.1.inv).subtype_mk _
  have near : d ⁻¹' ({1} : Set q.ker) ∈ 𝓝 (1 : U) := by
    apply ((isOpen_discrete _).preimage hd).mem_nhds
    change d 1 = 1
    exact Subtype.ext (show s 1 * (t 1)⁻¹ = 1 by simp)
  obtain ⟨O,ho,sub⟩ := (mem_nhds_subtype _ _ _).mp near
  obtain ⟨_,g,hg,lim⟩ := h
  ext a
  obtain ⟨n,hn⟩ := ((lim a).eventually_mem ho).exists
  obtain ⟨e,he⟩ := ext.onto (g^n)
  have pe : q e ∈ P := he.symm ▸ P.pow_mem hg n
  obtain ⟨b,hb,hbs⟩ := hs.2 e pe a
  obtain ⟨c,hc,hct⟩ := ht.2 e pe a
  have eq : c = b := Subtype.ext (hc.trans hb.symm)
  subst c
  have bo : b.val ∈ O := by rw [hb,he]; exact hn
  have hd1 : d b = 1 := sub (a := b) bo
  have eq' : s b = t b := mul_inv_eq_one.mp (congrArg Subtype.val hd1)
  rw [hbs,hct] at eq'
  exact (MulAut.conj e).injective eq'

variable [IsTopologicalGroup G] [TopologicalSpace T] [MulAction G T]
    (D : DepthGeometry G T) (x : T) {r : ℝ≥0}
    (j : SectionAt q (fun y => D.K y r))

include D x j in
theorem canonical_lift (ext : Extension q) (h : Contracts P U) :
    ∃! t : U →* E, EquivariantLift q P U t := by
  have e : EquivariantLift q P U (j.onGroup (h.paired D x r)) :=
    j.over_equiv _ (fun z => D.isOpen z r) (stable D) h.1
  exact ⟨_,e,fun _ k => h.unique ext k e⟩

end CuspidalInduction.Cover

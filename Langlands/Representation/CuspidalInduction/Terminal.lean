import Langlands.Representation.CuspidalInduction.Separation
/-! From terminal projectors to a single natural inducing orbit.
No choice of an isomorphism-class representative or of a conjugacy representative is made. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Induction
open scoped NNReal
universe u v w z
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
  {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}

/-- The orbit can be read from the projectors without choosing its base point. -/
def locus (P : X → Module.End κ V) : Set (X × Submodule κ V) :=
  {p | P p.1 ≠ 0 ∧ p.2 = LinearMap.range (P p.1)}

structure SeparatedFamily (π : Representation κ G V) (P : X → Module.End κ V) : Prop where
  equivariant : ∀ (g : G) (x : X) (v : V), P (g • x) (π g v) = π g (P x v)
  idempotent : ∀ x v, P x (P x v) = P x v
  orthogonal : ∀ x y, x ≠ y → ∀ v, P x (P y v) = 0

variable {P : X → Module.End κ V}

namespace SeparatedFamily

theorem translate (s : SeparatedFamily π P) (g : G) (x : X) :
    (LinearMap.range (P x)).map (π g) = LinearMap.range (P (g • x)) := by
  ext v
  constructor
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨π g v,s.equivariant g x v⟩
  · rintro ⟨v,rfl⟩
    refine ⟨P x (π g⁻¹ v), ⟨_,rfl⟩, ?_⟩
    rw [← s.equivariant]
    congr 1
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]

def fiber (s : SeparatedFamily π P) (x : X) :
    Subrepresentation (π.comp (MulAction.stabilizer G x).subtype) where
  toSubmodule := LinearMap.range (P x)
  apply_mem_toSubmodule := by
    intro g v hv
    obtain ⟨u,rfl⟩ := hv
    refine ⟨π g.val u,?_⟩
    have h := s.equivariant g.val x u
    rw [MulAction.mem_stabilizer_iff.mp g.property] at h
    exact h

theorem separates (s : SeparatedFamily π P) (x : X) :
    Separates π x (s.fiber x).toSubmodule P := by
  constructor
  · rintro g _ ⟨v,rfl⟩
    rw [s.equivariant,s.idempotent]
  · rintro y g _ ⟨v,rfl⟩ h
    rw [← s.equivariant]
    exact s.orthogonal _ _ (Ne.symm h) _

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem one_orbit (s : SeparatedFamily π P) (hπ : IsSmooth π) (hi : π.IsIrreducible)
    (x : X) (hx : P x ≠ 0) (ho : IsOpen (MulAction.stabilizer G x : Set G))
    (y : X) (hy : P y ≠ 0) : ∃ g : G, g • x = y := by
  classical
  by_contra! hn
  apply hy
  let H := MulAction.stabilizer G x
  let W := s.fiber x
  have hw : W.toSubmodule ≠ ⊥ := mt LinearMap.range_eq_bot.mp hx
  apply LinearMap.ext
  intro v
  obtain ⟨f,rfl⟩ := inducedInclusion_surjective hπ hi ho W hw v
  change P y (inducedInclusion π H ho W f) = 0
  unfold inducedInclusion
  rw [cosetSum_apply, map_finsum _ (hasFiniteSupport_cosetTerm H ho π
    W.toRepresentation (inclusion π H W) f)]
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  obtain ⟨k, rfl⟩ := Quotient.exists_rep q
  change P y (π k⁻¹ (eval H W.toRepresentation f.1 k).val) = 0
  exact (s.separates x).kills y k⁻¹ _ (eval H W.toRepresentation f.1 k).property (hn _)

theorem locus_eq (s : SeparatedFamily π P) (hπ : IsSmooth π) (hi : π.IsIrreducible)
    (x : X) (hx : P x ≠ 0) (ho : IsOpen (MulAction.stabilizer G x : Set G)) :
    locus P = orbitOf π x (LinearMap.range (P x)) := by
  ext p
  constructor
  · rintro ⟨hp,he⟩
    obtain ⟨g,hg⟩ := s.one_orbit hπ hi x hx ho p.1 hp
    exact ⟨g,hg,by rw [s.translate,hg,he]⟩
  · rintro ⟨g,hg,he⟩
    refine ⟨?_,by rw [← he,s.translate,hg]⟩
    intro hz
    have eq := s.translate g⁻¹ p.1
    rw [← hg,inv_smul_smul] at eq
    apply hx
    apply LinearMap.range_eq_bot.mp
    rw [← eq, hg,hz,LinearMap.range_zero,Submodule.map_bot]

theorem realizes (s : SeparatedFamily π P) (hπ : IsSmooth π) (hi : π.IsIrreducible)
    {K : X → ℝ≥0 → Subgroup G} (minimum : IsLeast (depths π K) (depth π K))
    (nonzero : ∃ x, P x ≠ 0)
    (openStab : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G))
    (fixed : ∀ x, LinearMap.range (P x) ≤ fixedVectors π (K x (depth π K)))
    (adm : ∀ x, FiniteDimensional κ (fixedVectors π (K x (depth π K)))) :
    Realizes π K (locus P) := by
  obtain ⟨x,hx⟩ := nonzero
  rw [s.locus_eq hπ hi x hx (openStab x)]
  exact realizes_of_separation hπ hi minimum (openStab x) (s.fiber x)
    (mt LinearMap.range_eq_bot.mp hx) (s.separates x) (fixed x) (adm x)

end SeparatedFamily
end CuspidalInduction

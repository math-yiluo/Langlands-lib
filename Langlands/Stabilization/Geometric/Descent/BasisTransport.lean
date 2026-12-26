import Langlands.Stabilization.Geometric.LocalizationProof

/-! # Comparison of geometric expansions on transported bases -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

universe u

variable {F : Type u} [Field F] [NumberField F] {G H : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {Y : GlobalCentralTorus H}
    {ζ : Z.Character} {ξ : Y.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}

/-- The local identifications used for a change of central extension.
The condition on supports only asks that incidence with a part lifts. -/
structure BasisTransport (D : DistributionBasis ζ S T) (E : DistributionBasis ξ S U) where
  test : T.space ≃ₗ[ℂ] U.space
  adm : ∀ f ∈ T.adm, test f ∈ U.adm
  null : ∀ f, test f ∈ E.stablyNull ↔ f ∈ D.stablyNull
  part : ζ.Part S ≃ ξ.Part S
  gamma : ∀ p, D.gamma p ≃ E.gamma (part p)
  delta : ∀ p, D.delta p ≃ E.delta (part p)
  ordinary : ∀ p i f, (E.A (part p) (gamma p i)).val (test f) = (D.A p i).val f
  extended : ∀ p i f, (E.B (part p) (delta p i)).val (test f) = (D.B p i).val f
  meets : ∀ p f, ¬ Disjoint (T.support f) (ζ.locus S p) →
    ¬ Disjoint (U.support (test f)) (ξ.locus S (part p))

namespace BasisTransport

variable (P : BasisTransport D E)

/-- The map on full ordinary labels. -/
def invariant : D.Γ ≃ E.Γ := Equiv.sigmaCongr P.part P.gamma

/-- The map on full extended endoscopic labels. -/
def endoscopic : D.ΔE ≃ E.ΔE := Equiv.sigmaCongr P.part P.delta

theorem stable_iff (d : D.ΔE) : P.endoscopic d ∈ E.Δ ↔ d ∈ D.Δ := by
  obtain ⟨p, i⟩ := d
  constructor
  · intro h f hf
    change (D.B p i).val f = 0
    rw [← P.extended]
    exact h ((P.null f).mpr hf)
  · intro h f hf
    obtain ⟨g, rfl⟩ := P.test.surjective f
    change (E.B (P.part p) (P.delta p i)).val (P.test g) = 0
    rw [P.extended]
    exact h ((P.null g).mp hf)

/-- Pull a distribution back in the ordinary basis. -/
def pull (p : ζ.Part S) : E.U (P.part p) ≃ₗ[ℂ] D.U p :=
  ((D.A p).equiv (E.A (P.part p)) (P.gamma p)).symm

theorem evaluate (p : ζ.Part S) (x : E.U (P.part p)) (f : T.space) :
    (P.pull p x).val f = x.val (P.test f) := by
  let a : D.U p →ₗ[ℂ] ℂ :=
    (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) f).comp (D.U p).subtype
  let b : E.U (P.part p) →ₗ[ℂ] ℂ :=
    (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) (P.test f)).comp (E.U (P.part p)).subtype
  have h : a.comp (P.pull p).toLinearMap = b := by
    apply (E.A (P.part p)).ext
    intro j
    obtain ⟨i, rfl⟩ := (P.gamma p).surjective j
    change (P.pull p (E.A (P.part p) (P.gamma p i))).val f = _
    rw [pull, Module.Basis.equiv_symm, Module.Basis.equiv_apply, Equiv.symm_apply_apply]
    exact (P.ordinary p i f).symm
  exact LinearMap.congr_fun h x

theorem pull_extended (p : ζ.Part S) :
    P.pull p = ((D.B p).equiv (E.B (P.part p)) (P.delta p)).symm := by
  apply (E.B (P.part p)).ext'
  intro j
  obtain ⟨i, rfl⟩ := (P.delta p).surjective j
  rw [Module.Basis.equiv_symm, Module.Basis.equiv_apply, Equiv.symm_apply_apply]
  exact Subtype.ext (LinearMap.ext fun f => (P.evaluate p _ f).trans (P.extended p i f))

theorem repr_A (p : ζ.Part S) (x : E.U (P.part p)) (i : D.gamma p) :
    (D.A p).repr (P.pull p x) i = (E.A (P.part p)).repr x (P.gamma p i) := by
  rw [pull, Module.Basis.equiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, Module.Basis.repr_reindex_apply]
  rfl

theorem repr_B (p : ζ.Part S) (x : E.U (P.part p)) (i : D.delta p) :
    (D.B p).repr (P.pull p x) i = (E.B (P.part p)).repr x (P.delta p i) := by
  rw [P.pull_extended, Module.Basis.equiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, Module.Basis.repr_reindex_apply]
  rfl

/-- Transport the entire family of semisimple parts. -/
def blocks (e : E.Blocks) : D.Blocks := fun p => P.pull p (e (P.part p))

theorem blockSum (e : E.Blocks) (f : T.space) :
    D.blockSum (P.blocks e) f = E.blockSum e (P.test f) := by
  unfold DistributionBasis.blockSum
  rw [← finsum_comp_equiv P.part]
  exact finsum_congr fun p => P.evaluate p _ f

theorem finite {e : E.Blocks} (he : E.FiniteOnSupports e) :
    D.FiniteOnSupports (P.blocks e) := by
  rintro X ⟨s, hs⟩
  let Y := ⋃ f ∈ s.image P.test, U.support f
  have hy : U.Bounded Y := ⟨s.image P.test, le_rfl⟩
  apply ((he Y hy).preimage P.part.injective.injOn).subset
  rintro p ⟨hp, hm⟩
  refine ⟨fun h => hp (by simp [blocks, h]), ?_⟩
  obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.mp hm
  obtain ⟨f, hf, hfx⟩ := Set.mem_iUnion₂.mp (hs hx)
  have ht := P.meets p f (Set.not_disjoint_iff.mpr ⟨x, hfx, hx'⟩)
  exact fun h => ht (h.mono_left (Set.subset_iUnion₂_of_subset (P.test f)
    (Finset.mem_image_of_mem P.test hf) le_rfl))

/-- Equality of forms on admissible tests suffices to compare every
distribution block at an admissible part. -/
theorem compare {d : D.Blocks} {e : E.Blocks}
    (hw : ζ.WeylConstant S) (hv : D.LocalVariation elliptic)
    (hd : D.FiniteOnSupports d) (he : E.FiniteOnSupports e)
    (h : ∀ f ∈ T.adm, D.blockSum d f = E.blockSum e (P.test f))
    (p : ζ.Part S) (hp : elliptic.allowed p) : d p = P.pull p (e (P.part p)) := by
  have he' := P.finite he
  have hfin : D.FiniteOnSupports (d - P.blocks e) := by
    intro X hX
    apply ((hd X hX).union (he' X hX)).subset
    rintro q ⟨hq, hx⟩
    by_cases hq' : d q = 0
    · exact Or.inr ⟨fun hz => hq (by simp [hq', hz]), hx⟩
    · exact Or.inl ⟨hq', hx⟩
  apply sub_eq_zero.mp
  apply (((localization D).2.2 hw).2.2 elliptic hv _ hfin).1.mp _ p hp
  intro f hf
  have hsub : D.blockSum (d - P.blocks e) f = D.blockSum d f - D.blockSum (P.blocks e) f :=
    finsum_sub_distrib ((localization D).2.1 d hd f).1 ((localization D).2.1 _ he' f).1
  rw [hsub, P.blockSum, h f hf, sub_self]

end BasisTransport
end Langlands.Stabilization.Geometric.Descent

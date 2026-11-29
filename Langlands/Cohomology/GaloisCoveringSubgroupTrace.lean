import Langlands.Cohomology.GaloisCovering
import Langlands.Cohomology.Tate.ZeroTransferDefinitions

/-! # Relative section trace in a tower of Galois coverings -/

noncomputable section

open CategoryTheory Opposite

universe u v w r

namespace Langlands.Cohomology.GaloisCovering

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {Γ : Type w} [Group Γ] {Y V X : C}
  (G : GaloisCovering J Γ Y X) {R : Type r} [CommRing R]
  (F : Sheaf J (ModuleCat.{r} R))

/-- Restriction along a Galois covering identifies sections on the base with
the invariant sections on the cover. -/
def sectionsEquivInvariants : F.obj.obj (op X) ≃ₗ[R] (G.rep F).ρ.invariants :=
  LinearEquiv.ofBijective
    ((F.obj.map G.p.op).hom.codRestrict (G.rep F).ρ.invariants (fun s => by
      intro γ
      change F.obj.map (G.deck γ⁻¹).op (F.obj.map G.p.op s) = F.obj.map G.p.op s
      rw [map_map_apply, G.deck_comp]))
    ⟨fun _ _ h => G.map_p_injective F (congrArg Subtype.val h), fun a => by
      obtain ⟨s, hs⟩ := G.exists_map_p_eq F a ((G.representation_invariant_iff F a).mp a.property)
      exact ⟨s, Subtype.ext hs⟩⟩

@[simp]
theorem coe_sectionsEquivInvariants (s : F.obj.obj (op X)) :
    ((G.sectionsEquivInvariants F s : (G.rep F).ρ.invariants) : (G.rep F).V) =
      F.obj.map G.p.op s := rfl

variable (H : Subgroup Γ) (P : GaloisCovering J H Y V)
  (hDeck : ∀ h : H, P.deck h = G.deck (h : Γ))
  [Fintype (Γ ⧸ H)]

private def restrictToSubgroupInvariants :
    F.obj.obj (op V) →ₗ[R] (Rep.res H.subtype (G.rep F)).ρ.invariants :=
  (F.obj.map P.p.op).hom.codRestrict _ (fun s h => by
    change F.obj.map (G.deck ((h⁻¹ : H) : Γ)).op (F.obj.map P.p.op s) = F.obj.map P.p.op s
    rw [← hDeck h⁻¹, map_map_apply, P.deck_comp])

/-- Relative trace sends a section over the intermediate object to the descent
of the coset norm of its restriction to the common Galois cover. -/
def subgroupTraceSections : F.obj.obj (op V) →ₗ[R] F.obj.obj (op X) :=
  (G.sectionsEquivInvariants F).symm.toLinearMap.comp
    ((Tate.cosetNorm H (G.rep F)).comp (G.restrictToSubgroupInvariants F H P hDeck))

/-- On the common cover the relative trace is the sum of the restrictions
along the inverse deck transformations indexed by left cosets. -/
theorem restrict_subgroupTraceSections (s : F.obj.obj (op V)) :
    F.obj.map G.p.op (G.subgroupTraceSections F H P hDeck s) =
      ∑ q : Γ ⧸ H, F.obj.map (G.deck q.out⁻¹).op (F.obj.map P.p.op s) := by
  let a := G.restrictToSubgroupInvariants F H P hDeck s
  have h := congrArg Subtype.val ((G.sectionsEquivInvariants F).apply_symm_apply
    (Tate.cosetNorm H (G.rep F) a))
  refine h.trans ?_
  change (∑ q : Γ ⧸ H, Tate.cosetAction H (G.rep F) a q) = _
  simp only [Tate.cosetAction_out]
  rfl

/-- For a factorization of the full covering through the intermediate object,
pullback followed by the relative trace multiplies sections by the index. -/
theorem subgroupTraceSections_restrict {p : V ⟶ X} (hp : P.p ≫ p = G.p)
    (s : F.obj.obj (op X)) :
    G.subgroupTraceSections F H P hDeck (F.obj.map p.op s) = Fintype.card (Γ ⧸ H) • s := by
  apply G.map_p_injective F
  rw [G.restrict_subgroupTraceSections, map_nsmul]
  simp only [map_map_apply, hp, G.deck_comp, Finset.sum_const, Finset.card_univ]

/-- Relative trace commutes with coefficient morphisms. -/
theorem subgroupTraceSections_naturality {F' : Sheaf J (ModuleCat.{r} R)} (f : F ⟶ F')
    (s : F.obj.obj (op V)) :
    f.hom.app (op X) (G.subgroupTraceSections F H P hDeck s) =
      G.subgroupTraceSections F' H P hDeck (f.hom.app (op V) s) := by
  apply G.map_p_injective F'
  rw [← ModuleCat.comp_apply, ← f.hom.naturality, ModuleCat.comp_apply,
    G.restrict_subgroupTraceSections, G.restrict_subgroupTraceSections, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [map_map_apply]
  exact ConcreteCategory.congr_hom (f.hom.naturality ((G.deck q.out⁻¹) ≫ P.p).op) s

/-- Relative trace commutes with restriction along a deck-equivariant map of towers. -/
theorem subgroupTraceSections_map {Y' V' X' : C} (G' : GaloisCovering J Γ Y' X')
    (P' : GaloisCovering J H Y' V') (hDeck' : ∀ h : H, P'.deck h = G'.deck (h : Γ))
    {a : Y' ⟶ Y} {b : V' ⟶ V} {c : X' ⟶ X} (hBase : a ≫ G.p = G'.p ≫ c)
    (hMiddle : a ≫ P.p = P'.p ≫ b) (hEquivariant : ∀ γ, G'.deck γ ≫ a = a ≫ G.deck γ)
    (s : F.obj.obj (op V)) :
    F.obj.map c.op (G.subgroupTraceSections F H P hDeck s) =
      G'.subgroupTraceSections F H P' hDeck' (F.obj.map b.op s) := by
  apply G'.map_p_injective F
  rw [map_map_apply, ← hBase, ← map_map_apply, G.restrict_subgroupTraceSections,
    G'.restrict_subgroupTraceSections, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [map_map_apply]
  rw [← Category.assoc a, ← hEquivariant, Category.assoc, hMiddle]

end Langlands.Cohomology.GaloisCovering

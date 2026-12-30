import Langlands.Ngo.Nonstandard.PointedCapOperators

/-! # Lattice invariants on an open chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

section
variable {C : Type*} [Category* C] {I : Type v} {J : Type w} {A A' B B' : C}
    {a : I → (A ⟶ A)} {b : J → (A' ⟶ A')}

/-- The given object represents the maps fixed by a family of operators. -/
def PresentsInvariants (a : I → (A ⟶ A)) (B : C) : Prop :=
  ∃ i : B ⟶ A, Mono i ∧ (∀ t, i ≫ a t = i) ∧
    ∀ (T : C) (f : T ⟶ A), (∀ t, f ≫ a t = f) → ∃ g : T ⟶ B, g ≫ i = f

theorem PresentsInvariants.iso (h : PresentsInvariants a B) (h' : PresentsInvariants a B') :
    Nonempty (B ≅ B') := by
  obtain ⟨i, _, hi, u⟩ := h
  obtain ⟨j, _, hj, v⟩ := h'
  obtain ⟨f, hf⟩ := v B i hi
  obtain ⟨g, hg⟩ := u B' j hj
  refine ⟨⟨f, g, (cancel_mono i).mp ?_, (cancel_mono j).mp ?_⟩⟩
  · rw [Category.assoc, hg, hf, Category.id_comp]
  · rw [Category.assoc, hf, hg, Category.id_comp]

/-- After identifying the ambient objects, mutual coverage of the two
families of operators suffices, even with different indexing sets. -/
theorem PresentsInvariants.transport (h : PresentsInvariants a B) (e : A ≅ A')
    (l : ∀ t, ∃ s, a t ≫ e.hom = e.hom ≫ b s)
    (r : ∀ s, ∃ t, a t ≫ e.hom = e.hom ≫ b s) : PresentsInvariants b B := by
  obtain ⟨i, _, hi, u⟩ := h
  refine ⟨i ≫ e.hom, inferInstance, ?_, ?_⟩
  · intro s
    obtain ⟨t, ht⟩ := r s
    rw [Category.assoc, ← ht, ← Category.assoc, hi]
  · intro T f hf
    have inv (t : I) : (f ≫ e.inv) ≫ a t = f ≫ e.inv := by
      obtain ⟨s, hs⟩ := l t
      apply (cancel_mono e.hom).mp
      rw [Category.assoc, hs, ← Category.assoc, Category.assoc f, e.inv_hom_id,
        Category.comp_id, hf]
    obtain ⟨g, hg⟩ := u T _ inv
    exact ⟨g, by rw [← Category.assoc, hg, Category.assoc, e.inv_hom_id, Category.comp_id]⟩
end

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Scheme.{u}}
    {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {A B : Heart ℓ X.left} {Γ : Type v} [CommGroup Γ]
    (j : U ⟶ (geometricFiberOver X).left) (hj : PreservesHeart ℓ j)

private local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

/-- Restrict a geometric action on the pullback of an arithmetic perverse sheaf. -/
def openOperator (ρ : Γ →* End ((stablePull ℓ X).obj A)) (g : Γ) :
    let T := (restrictHeart ℓ j hj).obj (PerverseAction.geometricGrade (X := X) A)
    T ⟶ T :=
  (restrictHeart ℓ j hj).map (ObjectProperty.homMk (ρ g).asHom)

/-- Restriction to the open preserves the universal property of the arithmetic stable part. -/
theorem IsStableDegree.openPart [IsOpenImmersion j]
    {ρ : Γ →* End ((stablePull ℓ X).obj A)} (h : IsStableDegree ℓ X ρ B) :
    PresentsInvariants (openOperator j hj ρ)
      ((restrictHeart ℓ j hj).obj (PerverseAction.geometricGrade (X := X) B)) := by
  let S := geometricFiberOver X
  have hE : IsFiniteOrGeometric (AlgebraicClosure k) :=
    .inr ⟨k, inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨_, _, _, L, _, adj, _⟩ := openIntermediate _ hE ℓ Fact.out S.left U S.hom j
  let P := restrictHeart ℓ X.hom.geometricFiberProj (geometric_preservesHeart X)
  let J := restrictHeart ℓ j hj
  let a : Γ → (P.obj A ⟶ P.obj A) := fun g => ObjectProperty.homMk (ρ g).asHom
  obtain ⟨r, hr⟩ := h
  have fixed (g : Γ) : P.map r.i ≫ a g = P.map r.i := by
    apply (heart ℓ S.left).ι.map_injective
    let F := stablePull ℓ X
    change F.map r.i ≫ (ρ g).asHom = F.map r.i
    have he : F.map r.i ≫ F.map (r.r ≫ r.i) = F.map r.i := by rw [← F.map_comp, r.retract_assoc]
    exact calc
      _ = (F.map r.i ≫ F.map (r.r ≫ r.i)) ≫ (ρ g).asHom := by rw [he]
      _ = _ := by rw [Category.assoc, hr.1 g, he]
  refine ⟨J.map (P.map r.i), inferInstance, fun g => ?_, ?_⟩
  · change J.map (P.map r.i) ≫ J.map (a g) = _
    rw [← J.map_comp, fixed]
  · intro T f hf
    let t := (adj.homEquiv T (P.obj A)).symm f
    have ht (g : Γ) : t ≫ a g = t := by
      unfold t
      rw [← adj.homEquiv_naturality_right_symm, show f ≫ J.map (a g) = f from hf g]
    have he : (t ≫ P.map r.r) ≫ P.map r.i = t := by
      rw [Category.assoc, ← P.map_comp]
      apply (heart ℓ S.left).ι.map_injective
      exact hr.2 _ t.hom (fun g => congrArg (fun q => q.hom) (ht g))
    refine ⟨(adj.homEquiv T (P.obj B)) (t ≫ P.map r.r), ?_⟩
    rw [← adj.homEquiv_naturality_right, he]
    exact (adj.homEquiv T _).apply_symm_apply f

namespace PointedAction
variable {M : Type u} [AddCommGroup M] {N : X.hom.geometricFiber → AddSubgroup M}
    (D : PointedAction ℓ X N)

/-- A family on the chart is cut out by the restricted cocharacters in each degree. -/
def IsOpenLatticePart (F : ℤ → Heart ℓ U) : Prop :=
  ∀ i, PresentsInvariants (openOperator j hj (D.lattice i)) (F i)

variable [Module.Finite ℤ M] {n : ℕ} [NeZero n] (r : HasComponentReduction n N)

/-- Frobenius descent and the local universal property supply the identification
with an arithmetic stable grading required by the cap chart. -/
theorem capChart_of_openPart [IrreducibleSpace (geometricFiberOver X).left] [IsOpenImmersion j]
    {e : M ≃+ M} (fr : D.LatticeFrobenius e) (model : (D.reduced r).HasCapModel j)
    {F : ℤ → Heart ℓ U} (part : D.IsOpenLatticePart j hj F) : HasStableCapChart.{u,u} F := by
  obtain ⟨B, hB⟩ := D.exists_stable r fr
  have stable := (D.stable_iff r B).mp hB
  exact D.stableCapChart r j hj model stable fun i => (part i).iso ((stable i).openPart j hj)

end PointedAction
end Langlands.Ngo.Nonstandard

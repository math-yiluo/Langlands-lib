import Langlands.Ngo.Nonstandard.ComponentExponent
import Langlands.Ngo.Nonstandard.WeilStableProjector
import Langlands.Ngo.Nonstandard.StableDirectImage

/-! # Stable gradings from the component action on a pointed chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

universe u v w
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.ProEtale Langlands.Henniart.Laumon
open Langlands.AlgebraicGeometry.EtaleRelationQuotient
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Counting CategoryTheory.Endofunctor

attribute [local instance 30000] adicDerived

variable {M : Type u} [AddCommGroup M] {n : ℕ}

section Sections
variable {Y : Scheme.{u}} {F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}

/-- Evaluate the image of a constant section on the identity étale test. -/
def componentSection (q : (constantSheaf Y.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ F) :
    M →+ F.obj.obj (op (Scheme.Etale.mk (𝟙 Y))) :=
  let U := op (Scheme.Etale.mk (𝟙 Y))
  ((toSheafify Y.smallEtaleTopology ((Functor.const Y.Etaleᵒᵖ).obj (AddCommGrpCat.of M))).app U ≫
    q.hom.app U).hom

theorem componentSection_comp {L : Type u} [AddCommGroup L] (f : M →+ L)
    (q : (constantSheaf Y.smallEtaleTopology _).obj (AddCommGrpCat.of L) ⟶ F) :
    componentSection ((constantSheaf Y.smallEtaleTopology _).map (AddCommGrpCat.ofHom f) ≫ q) =
      (componentSection q).comp f := by
  let U := op (Scheme.Etale.mk (𝟙 Y))
  have he := congrArg (fun t => NatTrans.app t U) (toSheafify_naturality
    Y.smallEtaleTopology ((Functor.const Y.Etaleᵒᵖ).map (AddCommGrpCat.ofHom f)))
  simp only [NatTrans.comp_app] at he
  exact congrArg (fun t => (t ≫ q.hom.app U).hom) he.symm

end Sections

private def modEquiv (n : ℕ) (e : M ≃+ M) : ModN M n ≃+ ModN M n := by
  let R := (LinearMap.range (LinearMap.lsmul ℤ M n)).toAddSubgroup
  refine QuotientAddGroup.congr R R e ?_
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e x, by simp⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨e.symm x, rfl⟩, by simp⟩

private theorem modSurj (n : ℕ) : Function.Surjective (ModN.mkQ (G := M) n) :=
  (LinearMap.range (LinearMap.lsmul ℤ M n)).mkQ_surjective

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] {N : X.hom.geometricFiber → AddSubgroup M}

/-- A geometric component action on the perverse cohomology of an arithmetic complex.
The component sheaf uses the given relations on the pointed geometric base. -/
structure PointedAction (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (N : X.hom.geometricFiber → AddSubgroup M) where
  total : Db ℓ X.left
  act : ∀ i, Multiplicative ((sheaf N).obj.obj (op (Scheme.Etale.mk (𝟙 X.hom.geometricFiber)))) →*
    End ((stablePull ℓ X).obj (perverseGrading X.hom total i))

namespace PointedAction
variable (D : PointedAction ℓ X N)

/-- Restrict the component action to constant cocharacters. -/
def lattice (i : ℤ) : Multiplicative M →*
    End ((stablePull ℓ X).obj (perverseGrading X.hom D.total i)) :=
  (D.act i).comp (componentSection (projection N)).toMultiplicative

variable [Module.Finite ℤ M] [NeZero n] (h : HasComponentReduction n N)

/-- The finite quotient action realizing the cocharacter action. -/
def reduced (h : HasComponentReduction n N) : PerverseAction ℓ X where
  total := D.total
  Γ := Multiplicative (ModN M n)
  action i := (D.act i).comp (componentSection h.exists.choose).toMultiplicative

omit [IsSeparated X.hom] in
theorem reduced_mk (i : ℤ) (m : M) :
    (D.reduced h).action i (Multiplicative.ofAdd (ModN.mkQ n m)) =
      D.lattice i (Multiplicative.ofAdd m) := by
  have he := componentSection_comp (ModN.mkQ (G := M) n) h.exists.choose
  rw [h.exists.choose_spec.2] at he
  unfold lattice
  rw [he]
  rfl

omit [IsSeparated X.hom] in
/-- Stable gradings are characterized by the entire lattice action, independently
of the chosen exponent. -/
theorem stable_iff (B : ℤ → Heart ℓ X.left) : (D.reduced h).Stable B ↔
    ∀ i, IsStableDegree ℓ X (D.lattice i) (B i) := by
  have hs (i : ℤ) (E : Db ℓ X.hom.geometricFiber)
      (j : E ⟶ (stablePull ℓ X).obj (perverseGrading X.hom D.total i)) :
      (∀ g, j ≫ ((D.reduced h).action i g).asHom = j) ↔
        ∀ g, j ≫ (D.lattice i g).asHom = j := by
    constructor
    · intro H m
      exact (D.reduced_mk h i m.toAdd) ▸ H (Multiplicative.ofAdd (ModN.mkQ n m.toAdd))
    · intro H g
      obtain ⟨m, hm⟩ := modSurj n g.toAdd
      have he : g = Multiplicative.ofAdd (ModN.mkQ n m) := congrArg Multiplicative.ofAdd hm.symm
      erw [he, D.reduced_mk h i m]
      exact H _
  apply forall_congr'
  intro i
  apply exists_congr
  intro r
  exact and_congr (hs _ _ _) (forall_congr' fun E => forall_congr' fun j =>
    imp_congr (hs _ E j) Iff.rfl)

attribute [local instance] PerverseAction.group PerverseAction.finite

local instance (priority := 31000) (Z : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (AdicSheaf ℓ Z) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

local instance (priority := 31000) (Z : Scheme.{u}) [Z.Over (Spec (.of k))] :
    HasDerivedCategory.{u + 1} (ProEtaleWeilSheaf k ℓ Z) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

/-- Frobenius transports the cocharacter endomorphisms by a lattice automorphism. -/
def LatticeFrobenius (e : M ≃+ M) : Prop :=
  let F := WeilSheaf.frobeniusPullback k ℓ X.left
  ∀ i : ℤ, let A := perverseGrading X.hom D.total i
           let B := (weilRealization k ℓ X).obj A.obj
           let θ := (IsoAlgebra.derivedStrIso F).hom.app B.obj
           let t := fun m => onWeilCarrier ℓ X (D.lattice i) (Multiplicative.ofAdd m)
           ∀ m : M, θ ≫ t m = F.mapDerivedCategory.map (t (e m)) ≫ θ

/-- The same Frobenius compatibility holds for the finite quotient action. -/
theorem normalizes {e : M ≃+ M} (he : D.LatticeFrobenius e) (i : ℤ) :
    FrobeniusNormalizes ℓ X ((D.reduced h).action i) := by
  let s := (Multiplicative.ofAdd.symm.trans (modEquiv n e).toEquiv).trans Multiplicative.ofAdd
  refine ⟨s, fun g => ?_⟩
  obtain ⟨m, hm⟩ := modSurj n g.toAdd
  have hg : g = Multiplicative.ofAdd (ModN.mkQ n m) := congrArg Multiplicative.ofAdd hm.symm
  rw [hg]
  have ht (x : M) : onWeilCarrier ℓ X ((D.reduced h).action i)
      (Multiplicative.ofAdd (ModN.mkQ n x)) =
      onWeilCarrier ℓ X (D.lattice i) (Multiplicative.ofAdd x) := by
    unfold onWeilCarrier
    erw [D.reduced_mk h i x]
    rfl
  have hs : s (Multiplicative.ofAdd (ModN.mkQ n m)) =
      Multiplicative.ofAdd (ModN.mkQ n (e m)) := rfl
  erw [hs, ht m, ht (e m)]
  exact he i m

/-- Arithmetic stable summands exist for the pointed component action. -/
theorem exists_stable {e : M ≃+ M} (he : D.LatticeFrobenius e) :
    ∃ B, (D.reduced h).Stable B := by
  let := Fintype.ofFinite (D.reduced h).Γ
  exact stableGrading_of_frobenius (D.normalizes h he)

open Hitchin

/-- On the anisotropic strata the full component action admits arithmetic
stable summands for the cocharacter lattice itself. -/
theorem stable_of_strata [Module.Free ℤ M] {G : Type v} [Group G] [Finite G]
    (ρ : Representation ℤ G M) {K : Type w} [Field K] [IsAlgClosed K] [CharZero K]
    (W₀ : (Multiplicative M →* Kˣ) → Subgroup G)
    (S : Langlands.Topology.FrontierStratification X.hom.geometricFiber)
    (F : S.Index → Subgroup G × Subgroup G) (hF : Monotone F)
    (ha : letI := Hitchin.latticeAction ρ; ∀ x : X.hom.geometricFiber, VanishingInvariants M (F (S.label x)))
    (A : PointedAction ℓ X (componentRelations ρ W₀ ∘ F ∘ S.label))
    {e : M ≃+ M} (he : A.LatticeFrobenius e) :
    ∃ B : ℤ → Heart ℓ X.left, ∀ i, IsStableDegree ℓ X (A.lattice i) (B i) := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hr := (componentReductions ρ W₀ S F hF ha).2.2
  obtain ⟨B, hB⟩ := A.exists_stable hr he
  exact ⟨B, (A.stable_iff hr B).mp hB⟩

end PointedAction
end Langlands.Ngo.Nonstandard

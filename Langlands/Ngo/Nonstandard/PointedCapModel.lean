import Langlands.Ngo.Nonstandard.PointedOpenInvariants

/-! # Pointed cap models from cocharacters and a Picard pairing -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.AlgebraicGeometry.EtaleRelationQuotient
open scoped CategoryTheory.Obj ENat

namespace Langlands.Ngo.Nonstandard.PointedAction
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal
attribute [local instance] PerverseAction.group PerverseAction.finite

variable {ℓ : ℕ} [Fact ℓ.Prime] {U : Scheme.{u}}
    {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {M : Type u} [AddCommGroup M] [Module.Finite ℤ M] {n : ℕ} [NeZero n]
    {N : X.hom.geometricFiber → AddSubgroup M}
    (D : PointedAction ℓ X N) (r : HasComponentReduction n N)
    (j : U ⟶ (geometricFiberOver X).left) (d : ℕ) {T : Db ℓ (geometricFiberOver X).left}
    (ω : CondensedQbarPairing ℓ (geometricFiberOver X).left
      ((ordinary ℓ (geometricFiberOver X).left (-1)).obj T))

private local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

/-- Data independent of the choice of defect bound. The pairing and dimension are
parameters so the same objects can occur in the Picard comparison. -/
def HasLiftedCaps : Prop :=
  let S := geometricFiberOver X
  let A := (D.reduced r).geometricTotal
  let P := (ordinary ℓ S.left (2 * (d : ℤ))).obj A
  ∃ (Y : Over (Spec (.of k))) (_ : LocallyOfFiniteType Y.hom) (_ : QuasiCompact Y.hom)
    (_ : IsSeparated Y.hom) (dim : ℕ) (_ : SmoothOfRelativeDimension dim Y.hom)
    (f : Y ⟶ X) (_ : IsProper f.left) (pushable : PushStable ℓ f.left) (ι : PadicAlgCl ℓ →+* ℂ)
    (s : ℕ) (h : HasMiddleCut ℓ S.left 0),
    (∀ x : X.left, topologicalKrullDim (f.left.fiber x) ≤ (d : ℕ∞)) ∧
    topologicalKrullDim S.left = (s : ℕ∞) ∧
    let F := (push ℓ f.left pushable).obj (𝟙_ (Db ℓ Y.left))
    let B := (pull ℓ X.hom.geometricFiberProj).obj F
    FilteredPerverseCohomology ι X F ∧ SplitPerverseDegrees ℓ h B ∧ Nonempty (Retract A B) ∧
    ∃ (σ : Multiplicative ((sheaf N).obj.obj (op (Scheme.Etale.mk (𝟙 X.hom.geometricFiber)))) →*
        End P) (tr : P ⟶ Mod.regular (coeff ℓ S.left))
      (L : A ⟶ A⟦(2 : ℤ)⟧) (c : T ⊗ A ⟶ A),
    let τ := σ.comp (componentSection r.exists.choose).toMultiplicative
    IsComponentTop N (σ.comp (componentSection (projection N)).toMultiplicative) tr ∧
    HasLefschetzPowers h L s d ∧ IsAlternatingCoefficientPairing ℓ S.left _ ω ∧
    HasAmbientCapFibers h c ω j ∧
    (∀ m : M, ∃ g : End A, D.IsLatticeLift r h m g ∧
      (ordinary ℓ S.left (2 * (d : ℤ))).mapEnd A g =
        σ (Multiplicative.ofAdd (componentSection (projection N) m)) ∧
      PerverseCommutes h L g.asHom ∧ T ◁ g.asHom ≫ c = c ≫ g.asHom) ∧
    (∀ (C : Db ℓ S.left) (q : Retract C A), T ◁ (q.r ≫ q.i) ≫ c = c ≫ (q.r ≫ q.i) →
      CharacterRealization ℓ S h 1 A C d ((D.reduced r).geometricAction h) τ →
      HasSimpleColumnTests S.hom h c q ω j)

variable {D r j d ω} {Q Z : Scheme.{u}} {p : Q ⟶ Z} {b : (geometricFiberOver X).left ⟶ Q}

/-- Supply the good ranks on the flat pullback of a defect chart. -/
theorem HasLiftedCaps.capModel (caps : D.HasLiftedCaps r j d ω) (flat : Flat b)
    (ranks : HasGoodCapRanks ω d p b j) : (D.reduced r).HasCapModel j := by
  obtain ⟨Y, _, _, _, dim, _, f, _, pushable, ι, s, h, bound, dimS, filtered, split, emb,
    σ, tr, L, c, top, hl, alt, fibers, lifts, cols⟩ := caps
  exact ⟨Y, inferInstance, inferInstance, inferInstance, dim, inferInstance, f, inferInstance,
    pushable, ι, s, d, h, bound, dimS, filtered, split, emb, L, T, c, ω, Q, Z, p, b, flat,
    ranks, hl, D.hasCapOperators r h d j σ tr L c ω top alt fibers lifts cols⟩

variable [IrreducibleSpace (geometricFiberOver X).left] [IsOpenImmersion j]

/-- A pointed anisotropic stratification determines a usable exponent.
The input on the open only tests invariance under the cocharacters. -/
theorem capChart_of_strata [Module.Free ℤ M] {G : Type v} [Group G] [Finite G]
    (ρ : Representation ℤ G M) {K : Type w} [Field K] [IsAlgClosed K] [CharZero K]
    (W₀ : (Multiplicative M →* Kˣ) → Subgroup G)
    (S : Langlands.Topology.FrontierStratification X.hom.geometricFiber)
    (F : S.Index → Subgroup G × Subgroup G) (hF : Monotone F)
    (ha : letI := Hitchin.latticeAction ρ; ∀ x : X.hom.geometricFiber, VanishingInvariants M (F (S.label x)))
    (A : PointedAction ℓ X (componentRelations ρ W₀ ∘ F ∘ S.label))
    {e : M ≃+ M} (fr : A.LatticeFrobenius e) (hj : PreservesHeart ℓ j)
    {V : ℤ → Heart ℓ U} (part : A.IsOpenLatticePart j hj V)
    (flat : Flat b) (ranks : HasGoodCapRanks ω d p b j)
    (caps : letI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
            A.HasLiftedCaps (componentReductions ρ W₀ S F hF ha).2.2 j d ω) :
    HasStableCapChart.{u,u} V := by
  let : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let red := (componentReductions ρ W₀ S F hF ha).2.2
  exact A.capChart_of_openPart j hj red fr (caps.capModel flat ranks) part

end Langlands.Ngo.Nonstandard.PointedAction

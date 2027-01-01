import Langlands.GroupScheme.Rational.BruhatFirstOrderStatement
import Langlands.GroupScheme.Rational.FaceSimpleRootRestriction
import Langlands.GroupScheme.Rational.SimpleRootFiberPinning
import Langlands.GroupScheme.Lie.RootOrbitRelativeWeights
import Langlands.GroupScheme.Reductive.SplitRootLieLineProof
import Langlands.GroupScheme.Torus.WeightSpaceScalarExtension
import Langlands.LinearAlgebra.SubmoduleFinrank
import Mathlib.FieldTheory.Finite.Basic

/-! # Frobenius-fixed simple roots and relative root multiplicity -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.SemisimpleTorusOrder

private theorem fixed_count {H X A B : Type*} [Group H] [MulAction H X]
    (φ : H) (hφ : ∀ g : H, ∃ n : ℕ, φ ^ n = g)
    (σ : Equiv.Perm A) (x : A → X) (hx : Function.Injective x)
    (hσ : ∀ a, x (σ a) = φ • x a)
    (p : A → B) (hp : Function.Surjective p)
    (fiber : B → Set X) (ho : ∀ a, MulAction.orbit H (x a) = fiber (p a))
    (m : B → ℕ) (hm : ∀ b, m b = (fiber b).ncard) :
    (Function.fixedPoints σ).ncard = Nat.card {b : B // m b = 1} := by
  have hsing (a : A) (ha : σ a = a) : fiber (p a) = {x a} := by
    have hall (g : H) : g • x a = x a := by
      obtain ⟨n, rfl⟩ := hφ g
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_smul, ih, ← hσ, ha]
    rw [← ho]
    exact Set.ext fun y => ⟨by rintro ⟨g, rfl⟩; exact hall g,
      fun h => (Set.mem_singleton_iff.mp h).symm ▸ MulAction.mem_orbit_self _⟩
  let q : Function.fixedPoints σ → {b : B // m b = 1} :=
    fun a => ⟨p a.val, by rw [hm, hsing _ a.property, Set.ncard_singleton]⟩
  refine Nat.card_congr (Equiv.ofBijective q ⟨?_, ?_⟩)
  · intro a b hab
    have he : p a.val = p b.val := congrArg Subtype.val hab
    apply Subtype.ext
    apply hx
    exact Set.singleton_injective (by rw [← hsing _ a.property, he, hsing _ b.property])
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := hp b
    rw [hm, ← ho, Set.ncard_eq_one] at hb
    obtain ⟨y, hy⟩ := hb
    have he (g : H) : g • x a = y :=
      Set.mem_singleton_iff.mp (hy ▸ (show g • x a ∈ MulAction.orbit H (x a) from ⟨g, rfl⟩))
    have ha : σ a = a := hx (by rw [hσ, he, ← he 1, one_smul])
    exact ⟨⟨a, ha⟩, rfl⟩

private theorem multiplicity_split
    {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S T : CommGroupScheme (Spec (CommRingCat.of K))}
    (hG : IsConnectedReductive G) (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    (f : S ⟶ T) (j : T.toGrp ⟶ G) (hj : IsMaximalTorus j) (hfin : (roots j).Finite)
    (a : characterLattice S) (ha : a ≠ 0) :
    Module.finrank K (weightSpace (CommGroupScheme.groupHom f ≫ j) a) =
      Nat.card {β : roots j // f ≫ β.val = a} := by
  classical
  let I := {β : roots j // f ≫ β.val = a}
  let g : I → characterLattice T := fun β => β.val.val
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (Subtype.ext h)
  let : Finite (roots j) := hfin
  let : Fintype I := Fintype.ofFinite I
  let : FiniteDimensional K (Additive (lieKernel G K)) := Lie.finiteDimensional_lieKernel G
  have hdim (β : I) : Module.finrank K (weightSpace j (g β)) = 1 := by
    obtain ⟨e⟩ := splitRootLieLine K G hG T hT j hj (g β) β.val.property
    rw [← e.finrank_eq, Module.finrank_self]
  have hind := isInternal_weightSpace_of_isSplitTorus K G T hT j
  have h := Langlands.Plancherel.finrank_biSup_eq_sum
    (hind.submodule_iSupIndep.comp hg) (Finset.univ : Finset I)
  rw [weightSpace_comp_eq_iSup_roots hT hS f j a ha]
  change Module.finrank K ↥(⨆ β : I, weightSpace j (g β)) = Nat.card I
  rw [Nat.card_eq_fintype_card]
  have heq : (⨆ β ∈ (Finset.univ : Finset I), weightSpace j (g β)) =
      ⨆ β, weightSpace j (g β) :=
    iSup_congr fun β => iSup_pos (Finset.mem_univ β)
  change Module.finrank K ↥(⨆ β ∈ (Finset.univ : Finset I), weightSpace j (g β)) = _ at h
  rw [heq] at h
  simpa [Function.comp_def, hdim] using h

open SimpleRootFiber

attribute [local instance] rootsGaloisAction

variable (k K : Type u) [Field k] [Fintype k] [Field K] [Algebra k K]
  [FiniteDimensional k K] [IsGalois k K]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
  (f : S ⟶ T) (j : T.toGrp ⟶ G)

local notation "b" => algebraBaseMap k K
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "j_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) j
local notation "i₀" => CommGroupScheme.groupHom f ≫ j

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

variable {J : Type u} [Fintype J]
  {P : RootDatum J
    (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
    (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))}
  [P.IsReduced]
  (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
    ((GroupScheme.baseChange (algebraBaseMap k K)).map j) P)
  (hf : IsMaximalSplitTorus (CommGroupScheme.groupHom f ≫ j))
  (hcent : (torusCentralizer (CommGroupScheme.groupHom f ≫ j)).IsRepresentedBy j)
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T).toGrp)
  (ν : cocharacterLattice S)
  (hν : IsGenericCocharacter (CommGroupScheme.groupHom f ≫ j) ν)

local notation "reg" => regular_root_pairing k K f j hP hf hcent hT ν hν
local notation "B₀" => IsRootDatumOf.regularCocharacterBase k K (P := P)
  (cocharacterLattice.baseChange b T (ν ≫ f)) reg

set_option maxHeartbeats 1200000 in
/-- The Frobenius action on the simple roots selected by the given generic
cocharacter has one fixed point for each simple relative root of multiplicity one. -/
theorem simple_fixed_count (hjc : IsClosedSubgroup j)
    (hGK : IsConnectedReductive G_K) (hjK : IsMaximalTorus (T := T_K) j_K) :
    (Function.fixedPoints (IsRootDatumOf.descendedRegularCocharacterSimpleAction
      k K j hP (ν ≫ f) reg (FiniteField.frobeniusAlgEquivOfAlgebraic k K))).ncard =
      multiplicityOneSimpleRootCount i₀ ν := by
  classical
  let : Finite K := Module.finite_of_finite k
  let : IsAffine T.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  let : Smooth (G_K).X.hom := hGK.smooth
  let : LocallyOfFiniteType (G_K).X.hom := inferInstance
  let μ := cocharacterLattice.baseChange b T (ν ≫ f)
  let C : Langlands.LinearAlgebra.RootDatumCoweightFace.Face P μ :=
    ⟨μ, reg, fun _ _ => Iff.rfl, B₀,
      IsRootDatumOf.regularCocharacterBase_support k K μ reg,
      Langlands.LinearAlgebra.RootDatumCoweightFace.coroot_span_zero_eq P μ μ
        (fun _ _ => Iff.rfl) B₀ (IsRootDatumOf.regularCocharacterBase_support k K μ reg)⟩
  let X := roots (T := T_K) (G := G_K) j_K
  let x : (B₀).support → X := fun t =>
    ⟨P.root t, by unfold X; rw [← hP.2.1]; exact ⟨t, rfl⟩⟩
  have hx : Function.Injective x := by
    intro t s hts
    exact Subtype.ext (P.root.injective (congrArg Subtype.val hts))
  let p : (B₀).support → simpleRelativeRoots i₀ ν := fun t =>
    ⟨restrictCharacter k K f hf.1.1 (P.root t),
      FaceSimpleRootRestriction.restrict_mem_simpleRelativeRoots k K f j hT
        (IsClosedSubgroup.baseChange b hjc) hP ν hf.1.1 (hf.of_comp hjc).isLargestSplitSubtorus
        rfl C t.property (reg t) (restrictCharacter_baseChange k K f hf.1.1 _).symm⟩
  have hp : Function.Surjective p := by
    intro a
    obtain ⟨t, ht⟩ := fiberSet_nonempty k K f j hP hf hcent hT ν hν hGK hjK a.property
    exact ⟨t, Subtype.ext ht⟩
  refine fixed_count (FiniteField.frobeniusAlgEquivOfAlgebraic k K) ?_ _ x hx ?_ p hp
    (fun a => rootRestrictionFiber k K j f a.val) ?_
    (fun a => Module.finrank k (weightSpace i₀ a.val)) ?_
  · intro g
    obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k K).surjective g
    exact ⟨n, hn⟩
  · intro t
    exact Subtype.ext (IsRootDatumOf.descendedRegularCocharacterSimpleAction_root
      k K j hP (ν ≫ f) reg _ t)
  · intro t
    exact rootOrbit_eq_restrictionFiber_of_torusCentralizer k K f j hf hjc hcent hT hP
      (p t).val (β := x t) (restrictCharacter_baseChange k K f hf.1.1 _).symm
  · intro a
    have hfin : X.Finite := by
      unfold X
      rw [← hP.2.1]
      exact Set.finite_range _
    rw [← finrank_weightSpace_baseChange (K := K) hf.1.1 i₀ a.val, CategoryTheory.Functor.map_comp]
    exact multiplicity_split hGK (hf.1.1.baseChange b) hT
      ((CommGroupScheme.baseChange b).map f) j_K hjK hfin _
      ((characterLattice.baseChangeEquiv b S hf.1.1).map_ne_zero_iff.mpr a.property.1.1.1)

end Langlands.GroupScheme.SemisimpleTorusOrder

import Langlands.Representation.Exponents.MaximalLeviBlockCounit
import Langlands.Representation.Exponents.MaximalLeviBlockTwists
import Langlands.Representation.Filtration.StepVanishing
import Langlands.Representation.Geometric.SelfIntersectionPieceNaturality
import Langlands.Representation.Geometric.RepresentedGeometricLemmaProof
import Langlands.Representation.Exponents.ArbitraryParabolicInduction
import Langlands.Representation.Classification.SegmentHeadSupportGeneric

/-! # Fullness of induction on a non-self-associate supercuspidal block

For a represented parabolic `P = MN` of `G`, a smooth representation `ρ` of `M(F)` that no
`g ∉ M(F)` normalizing `M` carries to an unramified twist of itself, and the twist block of
`ρ` (the representations of `M(F)` all of whose irreducible subquotients are unramified
twists of `ρ`), normalized induction `i_P` is full on the block, provided every object of
the block is supercuspidal. This is the fullness in Renard 2026, VII.1.3, Corollary (iii).

The proof uses the natural filtration of `r_P ∘ i_P` given by the geometric lemma for
`(P, P)`. Maps from the graded pieces at non-identity double cosets into the block vanish. At
the identity piece the counit `ε_X : r_P i_P X → X` descends to a map `β_X`, which is
bijective: surjective because the counit is, and injective because its kernel is a natural
subobject of `X` on which the descended map is both zero and surjective. Every map
`h : r_P i_P X → X'` into the block then factors as `ε_X ≫ g`.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

section Closure

universe uG uV

variable {Γ : Type uG} [Group Γ] [TopologicalSpace Γ]

/-- The twist block is closed under subquotients. -/
theorem InTwistBlock.of_isSubquotient {Ξ : Subgroup (Γ →ₜ* ℂˣ)}
    {ρ X Y : SmoothRep.{0, uG, uV} ℂ Γ} (hX : InTwistBlock Ξ ρ X)
    (hY : SmoothRep.IsSubquotient Y X) : InTwistBlock Ξ ρ Y :=
  fun σ hσ hσY => hX σ hσ (isSubquotient_trans' hσY hY)

/-- The twist block is closed under extensions: if `A → B → C` is exact at `B` and `A`, `C`
lie in the block, so does `B`. -/
theorem InTwistBlock.of_exact {Ξ : Subgroup (Γ →ₜ* ℂˣ)}
    {ρ A B C : SmoothRep.{0, uG, uV} ℂ Γ} (i : A ⟶ B) (q : B ⟶ C)
    (hex : LinearMap.range (SmoothRep.hom i).toLinearMap =
      LinearMap.ker (SmoothRep.hom q).toLinearMap)
    (hA : InTwistBlock Ξ ρ A) (hC : InTwistBlock Ξ ρ C) : InTwistBlock Ξ ρ B :=
  fun σ hσ hσB =>
    (Classification.SegmentHeadSupport.smooth_isSubquotient_or_of_exact hσ i q hex hσB).elim
      (hA σ hσ) (hC σ hσ)

/-- An intertwiner vanishing on an invariant submodule descends to the quotient by it. -/
def blockQuotientLift {A B : SmoothRep.{0, uG, uV} ℂ Γ}
    (S : Subrepresentation A.representation) (f : A ⟶ B)
    (h : S.toSubmodule ≤ LinearMap.ker (SmoothRep.hom f).toLinearMap) :
    SmoothRep.quotient A S ⟶ B :=
  SmoothRep.ofHom {
    toLinearMap := S.toSubmodule.liftQ (SmoothRep.hom f).toLinearMap h
    isIntertwining' g := by
      apply Submodule.linearMap_qext
      ext v
      exact Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom f) g v }

/-- The descended map on the class of `v` is the original map on `v`. -/
theorem blockQuotientLift_mkQ {A B : SmoothRep.{0, uG, uV} ℂ Γ}
    (S : Subrepresentation A.representation) (f : A ⟶ B)
    (h : S.toSubmodule ≤ LinearMap.ker (SmoothRep.hom f).toLinearMap) (v : A) :
    SmoothRep.hom (blockQuotientLift S f h) (SmoothRep.hom (SmoothRep.mkQ A S) v) =
      SmoothRep.hom f v :=
  rfl

end Closure

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G P M U : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance blockFullnessPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

section Beta

variable (hG : IsConnectedReductive G) {p : P ⟶ G} {l : M ⟶ P} {r : U ⟶ P}
  {hp : IsParabolicSubgroup p} {hl : IsRationalLeviSubgroup l}
  {hr : LeviSubgroup.IsGeometricUnipotentRadical r} {hmul : IsIso (subgroupMultiplication l r)}
  {n : ℕ}
  (s : RepFunctorFiltration
    (leviJacquetInductionFunctor.{u, max u v} p l r hp hr hl hmul p l r hp hr hl hmul) n)
  (t : Fin n)
  (C : letI := leviPointTopology l hl
    ObjectProperty (SmoothRep.{0, u, max u v} ℂ (rationalPoints M)))
  (hC : letI := leviPointTopology l hl
    ∀ X Y : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), C X →
      SmoothRep.IsSubquotient Y X → C Y)
  (hvan : letI := leviPointTopology l hl
    ∀ j : Fin n, j ≠ t → ∀ X W : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), C X → C W →
      ∀ f : (s.graded j).obj X ⟶ SmoothRep.toRep.obj W, f = 0)

/-- The counit `ε_X : r_P i_P X → X`, as a map of representations out of the value of
`r_P ∘ i_P` that carries the geometric-lemma filtration. -/
def leviCounitRep
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)) :
    letI := leviPointTopology l hl
    (leviJacquetInductionFunctor.{u, max u v} p l r hp hr hl hmul p l r hp hr hl hmul).obj X ⟶
      SmoothRep.toRep.obj X :=
  letI := leviPointTopology l hl
  SmoothRep.toRep.map (leviCounit.{u, v} hG p l r hp hl hr hmul X)

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
include hvan in
/-- For `X` and `W` in the class, every map `(r_P ∘ i_P) X → W` kills the step `F_t X`, the
step just below the distinguished graded piece `t`. -/
theorem kills_of_mem
    {X W : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)}
    (hX : C X) (hW : C W)
    (h : letI := leviPointTopology l hl
      (leviJacquetInductionFunctor.{u, max u v} p l r hp hr hl hmul p l r hp hr hl hmul).obj X ⟶
        SmoothRep.toRep.obj W) :
    s.Kills X h t.castSucc :=
  letI := leviPointTopology l hl
  s.kills_of_graded_below X h t.castSucc fun j hj f =>
    hvan j (ne_of_lt (Fin.castSucc_lt_castSucc_iff.mp hj)) X W hX hW f

/-- The map `β_X` from the distinguished graded piece of `r_P i_P X` to `X` induced by the
counit. -/
def blockBeta
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (hX : C X) :
    letI := leviPointTopology l hl
    (s.graded t).obj X ⟶ SmoothRep.toRep.obj X :=
  letI := leviPointTopology l hl
  s.descendGraded X (leviCounitRep.{u, v} hG X) t
    (kills_of_mem.{u, v} s t C hvan hX hX (leviCounitRep.{u, v} hG X))

/-- `β_X` on the class of a vector `v` of the step `t + 1` is the counit of `v`. -/
theorem blockBeta_projection
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (hX : C X) (v : (s.step t.succ).representation X) :
    (blockBeta.{u, v} hG s t C hvan X hX).hom
        (((s.step t.castSucc).quotientProjection (s.step t.succ) X).hom v) =
      (leviCounitRep.{u, v} hG X).hom v.1 :=
  rfl

/-- Naturality of `β`. -/
theorem blockBeta_naturality
    {X Y : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)}
    (hX : C X) (hY : C Y) (f : X ⟶ Y) (w : (s.graded t).obj X) :
    letI := leviPointTopology l hl
    (blockBeta.{u, v} hG s t C hvan Y hY).hom (((s.graded t).map f).hom w) =
      SmoothRep.hom f ((blockBeta.{u, v} hG s t C hvan X hX).hom w) := by
  let := leviPointTopology l hl
  obtain ⟨w, rfl⟩ := (s.step t.castSucc).quotientProjection_surjective (s.step t.succ) X w
  exact congrArg (fun φ => SmoothRep.hom φ w.1)
    (leviCounit_naturality.{u, v} hG p l r hp hl hr hmul f)

include hC in
/-- `β_X` is surjective: the composite of the counit with the projection onto `X / im β_X`
kills the step `t + 1` and maps the higher pieces into the class, so it vanishes, and the
counit is surjective. -/
theorem blockBeta_surjective
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (hX : C X) : Function.Surjective (blockBeta.{u, v} hG s t C hvan X hX).hom := by
  let := leviPointTopology l hl
  let R : Subrepresentation X.representation := (blockBeta.{u, v} hG s t C hvan X hX).hom.range
  have hQ : C (SmoothRep.quotient X R) :=
    hC X _ hX (SmoothRep.quotient_isQuotient R).isSubquotient
  have hzero : (leviCounitRep.{u, v} hG X ≫ SmoothRep.toRep.map (SmoothRep.mkQ X R) :
      (leviJacquetInductionFunctor.{u, max u v} p l r hp hr hl hmul p l r hp hr hl hmul).obj X ⟶
        _) = 0 := by
    refine s.eq_zero_of_kills_of_graded_above X _ t.succ ?_ ?_
    · intro v hv
      have hmem : (leviCounitRep.{u, v} hG X).hom v ∈ R :=
        ⟨_, blockBeta_projection.{u, v} hG s t C hvan X hX ⟨v, hv⟩⟩
      exact (Submodule.Quotient.mk_eq_zero R.toSubmodule).mpr hmem
    · intro j hj f
      refine hvan j ?_ X _ hX hQ f
      rintro rfl
      exact absurd hj (not_le.mpr Fin.castSucc_lt_succ)
  intro x
  obtain ⟨y, rfl⟩ := leviCounit_surjective.{u, v} hG p l r hp hl hr hmul X x
  have hy := congrArg (fun φ => φ.hom y) hzero
  exact (Submodule.Quotient.mk_eq_zero R.toSubmodule).mp hy

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
include hvan in
/-- For `X` and `X'` in the class: if every map from the distinguished graded piece `t` of
`r_P i_P X` into `X'` vanishes, every map `r_P i_P X → X'` is zero. The other graded pieces
are covered by `hvan`. -/
theorem eq_zero_of_forall_graded
    {X X' : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)}
    (hX : C X) (hX' : C X')
    (ht : letI := leviPointTopology l hl
      ∀ f : (s.graded t).obj X ⟶ SmoothRep.toRep.obj X', f = 0)
    (h : letI := leviPointTopology l hl
      (leviJacquetInductionFunctor.{u, max u v} p l r hp hr hl hmul p l r hp hr hl hmul).obj X ⟶
        SmoothRep.toRep.obj X') : h = 0 := by
  let := leviPointTopology l hl
  refine s.eq_zero_of_kills_of_graded_above X h 0 (s.kills_zero X h) fun j _ f => ?_
  by_cases hj : j = t
  · subst hj
    exact ht f
  · exact hvan j hj X X' hX hX' f

variable {zt : rationalPoints G}
  (Dt : GeometricLemmaIntersectionDatum p l r hp hr hl hmul p l r hp hr hl hmul zt)
  [IsIso Dt.p'] (θ : s.graded t ≅ Dt.pieceFunctor)

/-- The linear map `γ_X = β_X ∘ θ⁻¹ ∘ T_X⁻¹ : X → X`, where `T_X = Dt.selfPieceEquiv X`
identifies the piece of the datum `Dt` with `X`. -/
def blockGamma
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (hX : C X) : X →ₗ[ℂ] X :=
  letI := leviPointTopology l hl
  (blockBeta.{u, v} hG s t C hvan X hX).hom.toLinearMap ∘ₗ (θ.inv.app X).hom.toLinearMap ∘ₗ
    (Dt.selfPieceEquiv X).symm.toLinearMap

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] [IsIso Dt.p'] in
/-- The inverse of `θ` undoes `θ`. -/
theorem graded_iso_inv_hom_apply
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (w : (s.graded t).obj X) : (θ.inv.app X).hom ((θ.hom.app X).hom w) = w := by
  simp

/-- `β_X = γ_X ∘ T_X ∘ θ`. -/
theorem blockBeta_eq_blockGamma
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (hX : C X) (w : (s.graded t).obj X) :
    (blockBeta.{u, v} hG s t C hvan X hX).hom w =
      blockGamma.{u, v} hG s t C hvan Dt θ X hX (Dt.selfPieceEquiv X ((θ.hom.app X).hom w)) := by
  simp only [blockGamma, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  exact congrArg (blockBeta.{u, v} hG s t C hvan X hX).hom
    (graded_iso_inv_hom_apply.{u, v} s t Dt θ X w).symm

/-- `γ_X` is a twisted intertwiner: `γ_X (X (α m) y) = X m (γ_X y)`, with `α` the
automorphism `Dt.selfConjugation` of `M(F)` given by conjugation by the representative `zt`
of the double coset of `Dt`. -/
theorem blockGamma_twisted
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (hX : C X) (m : rationalPoints M) (y : X) :
    letI := leviPointTopology l hl
    blockGamma.{u, v} hG s t C hvan Dt θ X hX
        (X.representation (rationalPoints.map Dt.selfConjugation.hom m) y) =
      X.representation m (blockGamma.{u, v} hG s t C hvan Dt θ X hX y) := by
  let := leviPointTopology l hl
  have hT : (Dt.selfPieceEquiv X).symm
      (X.representation (rationalPoints.map Dt.selfConjugation.hom m) y) =
        (Dt.pieceFunctor.obj X).ρ m ((Dt.selfPieceEquiv X).symm y) := by
    apply (Dt.selfPieceEquiv X).injective
    rw [LinearEquiv.apply_symm_apply, Dt.selfPieceEquiv_representation,
      LinearEquiv.apply_symm_apply]
  simp only [blockGamma, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [hT]
  simp only [Representation.IntertwiningMap.toLinearMap_apply]
  rw [Rep.hom_comm_apply (θ.inv.app X), Rep.hom_comm_apply (blockBeta.{u, v} hG s t C hvan X hX)]
  rfl

/-- Naturality of `γ`. -/
theorem blockGamma_naturality
    {X Y : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)}
    (hX : C X) (hY : C Y) (f : X ⟶ Y) (y : X) :
    letI := leviPointTopology l hl
    blockGamma.{u, v} hG s t C hvan Dt θ Y hY (SmoothRep.hom f y) =
      SmoothRep.hom f (blockGamma.{u, v} hG s t C hvan Dt θ X hX y) := by
  let := leviPointTopology l hl
  have h1 : (Dt.selfPieceEquiv Y).symm (SmoothRep.hom f y) =
      (Dt.pieceFunctor.map f).hom ((Dt.selfPieceEquiv X).symm y) := by
    apply (Dt.selfPieceEquiv Y).injective
    rw [LinearEquiv.apply_symm_apply, Dt.selfPieceEquiv_naturality,
      LinearEquiv.apply_symm_apply]
  have h2 : ∀ w, (θ.inv.app Y).hom ((Dt.pieceFunctor.map f).hom w) =
      ((s.graded t).map f).hom ((θ.inv.app X).hom w) := by
    intro w
    simp
  simp only [blockGamma, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h1]
  simp only [Representation.IntertwiningMap.toLinearMap_apply]
  rw [h2, blockBeta_naturality.{u, v} hG s t C hvan hX hY f]

include hC in
/-- `γ_X` is surjective, since `β_X` is. -/
theorem blockGamma_surjective
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (hX : C X) : Function.Surjective (blockGamma.{u, v} hG s t C hvan Dt θ X hX) := fun x => by
  obtain ⟨w, hw⟩ := blockBeta_surjective.{u, v} hG s t C hC hvan X hX x
  exact ⟨_, (blockBeta_eq_blockGamma.{u, v} hG s t C hvan Dt θ X hX w).symm.trans hw⟩

include hC in
/-- `γ_X` is injective: its kernel is a subrepresentation of `X` (since `γ_X` is a twisted
intertwiner for the bijective conjugation `α`), hence lies in the class; by naturality `γ`
vanishes on the kernel, while it is surjective there. -/
theorem blockGamma_injective
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (hX : C X) : Function.Injective (blockGamma.{u, v} hG s t C hvan Dt θ X hX) := by
  let := leviPointTopology l hl
  let K : Subrepresentation X.representation :=
    { toSubmodule := LinearMap.ker (blockGamma.{u, v} hG s t C hvan Dt θ X hX)
      apply_mem_toSubmodule := by
        intro m y hy
        obtain ⟨m, rfl⟩ : ∃ m', rationalPoints.map Dt.selfConjugation.hom m' = m :=
          ⟨rationalPoints.map Dt.selfConjugation.inv m, by
            rw [← pointMap_comp_apply, Iso.inv_hom_id]
            rfl⟩
        change blockGamma.{u, v} hG s t C hvan Dt θ X hX _ = 0
        rw [blockGamma_twisted, show blockGamma.{u, v} hG s t C hvan Dt θ X hX y = 0 from hy,
          map_zero] }
  have hK : C (SmoothRep.subrepresentation X K) :=
    hC X _ hX (SmoothRep.subrepresentation_isSubrepresentation K).isSubquotient
  have hzero : ∀ x, blockGamma.{u, v} hG s t C hvan Dt θ _ hK x = 0 := by
    intro x
    apply SmoothRep.subtype_injective X K
    rw [map_zero, ← blockGamma_naturality.{u, v} hG s t C hvan Dt θ hK hX (SmoothRep.subtype X K)]
    exact x.2
  refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
  obtain ⟨x, hx⟩ := blockGamma_surjective.{u, v} hG s t C hC hvan Dt θ _ hK ⟨y, hy⟩
  rw [hzero] at hx
  exact congrArg Subtype.val hx.symm

include hC Dt θ in
/-- `β_X` is bijective. -/
theorem blockBeta_bijective
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (hX : C X) : Function.Bijective (blockBeta.{u, v} hG s t C hvan X hX).hom := by
  refine ⟨fun w w' h => ?_, blockBeta_surjective.{u, v} hG s t C hC hvan X hX⟩
  rw [blockBeta_eq_blockGamma.{u, v} hG s t C hvan Dt θ X hX w,
    blockBeta_eq_blockGamma.{u, v} hG s t C hvan Dt θ X hX w'] at h
  have h1 := (Dt.selfPieceEquiv X).injective (blockGamma_injective.{u, v} hG s t C hC hvan Dt θ X hX h)
  rw [← graded_iso_inv_hom_apply.{u, v} s t Dt θ X w, ← graded_iso_inv_hom_apply.{u, v} s t Dt θ X w', h1]

include hC hvan Dt θ in
/-- Every map `r_P i_P X → X'` between objects of the class factors through the counit:
it kills the steps below `t`, so descends to the piece at `t`, which `β_X` identifies with
`X`; the difference with the factored map kills the step `t + 1`, hence vanishes. -/
theorem blockCounit_factor
    {X X' : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)}
    (hX : C X) (hX' : C X')
    (h : letI := leviPointTopology l hl
      (leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj
        ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X) ⟶ X') :
    letI := leviPointTopology l hl
    ∃ g : X ⟶ X', h = leviCounit.{u, v} hG p l r hp hl hr hmul X ≫ g := by
  let := leviPointTopology l hl
  let hR : (leviJacquetInductionFunctor.{u, max u v} p l r hp hr hl hmul p l r hp hr hl
      hmul).obj X ⟶ SmoothRep.toRep.obj X' := SmoothRep.toRep.map h
  let hd := s.descendGraded X hR t (kills_of_mem.{u, v} s t C hvan hX hX' hR)
  let E := (blockBeta.{u, v} hG s t C hvan X hX).hom.ofBijective
    (blockBeta_bijective.{u, v} hG s t C hC hvan Dt θ X hX)
  let g : X ⟶ X' := SmoothRep.ofHom (hd.hom.comp E.symm.toIntertwiningMap)
  refine ⟨g, ?_⟩
  have hE : ∀ w, E.symm ((blockBeta.{u, v} hG s t C hvan X hX).hom w) = w := fun w =>
    E.toLinearEquiv.symm_apply_apply w
  have hzero : hR - leviCounitRep.{u, v} hG X ≫ SmoothRep.toRep.map g = 0 := by
    refine s.eq_zero_of_kills_of_graded_above X _ t.succ ?_ ?_
    · intro v hv
      rw [Rep.sub_hom, Representation.IntertwiningMap.coe_sub, Pi.sub_apply, sub_eq_zero]
      change hR.hom v = hd.hom (E.symm ((leviCounitRep.{u, v} hG X).hom v))
      have key : E.symm ((leviCounitRep.{u, v} hG X).hom v) =
          ((s.step t.castSucc).quotientProjection (s.step t.succ) X).hom ⟨v, hv⟩ :=
        hE (((s.step t.castSucc).quotientProjection (s.step t.succ) X).hom ⟨v, hv⟩)
      rw [key]
      rfl
    · intro j hj f
      refine hvan j ?_ X X' hX hX' f
      rintro rfl
      exact absurd hj (not_le.mpr Fin.castSucc_lt_succ)
  have h2 : hR = leviCounitRep.{u, v} hG X ≫ SmoothRep.toRep.map g := sub_eq_zero.mp hzero
  apply SmoothRep.hom_ext'
  exact congrArg Rep.Hom.hom h2

end Beta

section Main

variable (hG : IsConnectedReductive G) (p : P ⟶ G) (l : M ⟶ P) (r : U ⟶ P)
  (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
  (hr : LeviSubgroup.IsGeometricUnipotentRadical r) (hmul : IsIso (subgroupMultiplication l r))
  (ρ : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
  (hw : letI := leviPointTopology l hl
    ¬ ∃ (g : rationalPoints G) (φ : M ≅ M),
      φ.hom ≫ l ≫ p = l ≫ p ≫ (G.innerIso g).hom ∧ g ∉ pointImage (l ≫ p) ∧
      ∃ ψ : Plancherel.unramifiedCharacters
          (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul),
        ∃ T : ρ ≃ₗ[ℂ] ρ, ∀ (m : rationalPoints M) (x : ρ),
          T (ρ.representation m x) =
            (((ψ : rationalPoints M →ₜ* ℂˣ) (rationalPoints.map φ.hom m) : ℂˣ) : ℂ) •
              ρ.representation (rationalPoints.map φ.hom m) (T x))
  (hsc : haveI := hl.isConnectedReductive.isAffineHom
    letI := leviPointTopology l hl
    haveI := leviPoints_locallyCompactSpace p l hp hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    ∀ X : SmoothRep.{0, u, max u v} ℂ (rationalPoints M),
      InTwistBlock (Plancherel.unramifiedCharacters
        (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ X →
    ∀ (P' M' U' : GroupScheme (Spec (CommRingCat.of k)))
      (p' : P' ⟶ M) (l' : M' ⟶ P') (r' : U' ⟶ P')
      (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
      (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
      (hmul' : IsIso (subgroupMultiplication l' r')),
      ¬ IsIso p' → Subsingleton ((jacquetFunctor p' l' r' hp' hr' hl' hmul').obj X))

include hG hw hsc in
/-- For a represented parabolic `P = MN` and a representation `ρ` of `M(F)` that no
`g ∉ M(F)` normalizing `M` carries to an unramified twist of itself, every map
`h : r_P i_P X → X'` between objects of the twist block of `ρ` factors through the counit
`ε_X`, provided the proper Jacquet modules of every object of the block vanish. -/
theorem leviCounit_factor_of_inTwistBlock
    {X X' : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)}
    (hX : letI := leviPointTopology l hl
      InTwistBlock (Plancherel.unramifiedCharacters
        (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ X)
    (hX' : letI := leviPointTopology l hl
      InTwistBlock (Plancherel.unramifiedCharacters
        (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ X')
    (h : letI := leviPointTopology l hl
      (leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj
        ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X) ⟶ X') :
    letI := leviPointTopology l hl
    ∃ g : X ⟶ X', h = leviCounit.{u, v} hG p l r hp hl hr hmul X ≫ g := by
  classical
  let := leviPointTopology l hl
  let C : ObjectProperty (SmoothRep.{0, u, max u v} ℂ (rationalPoints M)) :=
    InTwistBlock (Plancherel.unramifiedCharacters
      (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ
  have hC : ∀ X Y : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), C X →
      SmoothRep.IsSubquotient Y X → C Y := fun _ _ hX hY => InTwistBlock.of_isSubquotient hX hY
  obtain ⟨n, c, z, hz, D, e, s, hs⟩ :=
    representedGeometricLemma.{u, max u v} k G hG P M U P M U p l r hp hl hr hmul
      p l r hp hl hr hmul
  let i₀ := identityDoubleCosetIndex (pointImage p) c
  let t : Fin n := e.symm i₀
  have hvan : ∀ j : Fin n, j ≠ t → ∀ X W : SmoothRep.{0, u, max u v} ℂ (rationalPoints M),
      C X → C W → ∀ f : (s.graded j).obj X ⟶ SmoothRep.toRep.obj W, f = 0 := by
    intro j hj X W hX hW f
    have hej : e j ≠ i₀ := fun h => hj (e.symm_apply_eq.mpr h.symm).symm
    exact s.graded_hom_eq_zero_of_iso j (hs j).some X
      (fun f' => pieceFunctor_hom_eq_zero_of_inTwistBlock.{u, v} (D (e j))
        (not_mem_pointImage_levi_of_ne_identityDoubleCosetIndex p l c z hz hej).1 ρ hw hX hW
        (hsc X hX) f') f
  by_cases hiso : IsIso (D (e t)).p'
  · exact blockCounit_factor.{u, v} hG s t C hC hvan (D (e t)) (hs t).some hX hX' h
  · refine ⟨0, ?_⟩
    have hsub : Subsingleton ((D (e t)).pieceFunctor.obj X) :=
      (D (e t)).subsingleton_pieceFunctor_obj X
        (hsc X hX _ _ _ (D (e t)).p' (D (e t)).l' (D (e t)).r' (D (e t)).hp' (D (e t)).hl'
          (D (e t)).hr' (D (e t)).hmul' hiso)
    have h0 := eq_zero_of_forall_graded.{u, v} s t C hvan hX hX'
      (fun f => s.graded_hom_eq_zero_of_iso t (hs t).some X (fun f' => by
        apply Rep.hom_ext
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        rw [@Subsingleton.elim _ hsub x 0, map_zero, map_zero]) f)
      (SmoothRep.toRep.map h)
    rw [Limits.comp_zero]
    apply SmoothRep.hom_ext'
    exact congrArg Rep.Hom.hom h0

include hG hw hsc in
/-- The fullness in Renard VII.1.3, Corollary (iii): for a represented parabolic
`P = MN` and a representation `ρ` of `M(F)` that no `g ∉ M(F)` normalizing `M` carries to an
unramified twist of itself, normalized induction `i_P` is full on the twist block of `ρ`
(the representations all of whose irreducible subquotients are unramified twists of `ρ`),
provided the proper Jacquet modules of every object of the block vanish. -/
theorem leviInduction_full_of_inTwistBlock :
    letI := leviPointTopology l hl
    (ObjectProperty.ι (InTwistBlock (Plancherel.unramifiedCharacters
        (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ :
        ObjectProperty (SmoothRep.{0, u, max u v} ℂ (rationalPoints M))) ⋙
      leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).Full :=
  letI := leviPointTopology l hl
  leviInduction_full_of_factor.{u, v} hG p l r hp hl hr hmul _ fun _ _ hX hX' h =>
    leviCounit_factor_of_inTwistBlock.{u, v} hG p l r hp hl hr hmul ρ hw hsc hX hX' h

include hG hw hsc in
/-- Under the hypotheses of `leviCounit_factor_of_inTwistBlock`, every map from the kernel
of the counit `ε_X : r_P i_P X → X` to an object `X'` of the block vanishes. For
`g : ker ε_X → X'`, let `N ⊆ ker ε_X` be the kernel of `g`. The quotient `Q = r_P i_P X / N`
is an extension of `X` by `ker ε_X / N`, which embeds in `X'`, so `Q` lies in the block; the
projection `r_P i_P X → Q` then factors through `ε_X`, so it kills `ker ε_X`, that is,
`ker ε_X ⊆ N`. -/
theorem leviCounit_kernel_hom_eq_zero
    {X X' : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)}
    (hX : letI := leviPointTopology l hl
      InTwistBlock (Plancherel.unramifiedCharacters
        (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ X)
    (hX' : letI := leviPointTopology l hl
      InTwistBlock (Plancherel.unramifiedCharacters
        (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ X')
    (g : letI := leviPointTopology l hl
      SmoothRep.kernel (leviCounit.{u, v} hG p l r hp hl hr hmul X) ⟶ X')
    (x : letI := leviPointTopology l hl
      SmoothRep.kernel (leviCounit.{u, v} hG p l r hp hl hr hmul X)) :
    letI := leviPointTopology l hl
    SmoothRep.hom g x = 0 := by
  classical
  let := leviPointTopology l hl
  let ε := leviCounit.{u, v} hG p l r hp hl hr hmul X
  let F := (leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj
    ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X)
  let incl : SmoothRep.kernel ε ⟶ F := SmoothRep.kernelι ε
  let N : Subrepresentation F.representation := (SmoothRep.hom (SmoothRep.kernelι g ≫ incl)).range
  let Q := SmoothRep.quotient F N
  let π : F ⟶ Q := SmoothRep.mkQ F N
  have hNε : N.toSubmodule ≤ LinearMap.ker (SmoothRep.hom ε).toLinearMap := by
    rintro _ ⟨y, rfl⟩
    exact (SmoothRep.hom (SmoothRep.kernelι g) y).2
  let εbar : Q ⟶ X := blockQuotientLift N ε hNε
  let Nk : Subrepresentation (SmoothRep.kernel ε).representation := (SmoothRep.hom g).ker
  let A := SmoothRep.quotient (SmoothRep.kernel ε) Nk
  let gbar : A ⟶ X' := blockQuotientLift Nk g le_rfl
  have hgbar : Function.Injective (SmoothRep.hom gbar) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := SmoothRep.mkQ_surjective _ Nk a
    obtain ⟨b, rfl⟩ := SmoothRep.mkQ_surjective _ Nk b
    have hab' : SmoothRep.hom g a = SmoothRep.hom g b := hab
    change Submodule.Quotient.mk a = Submodule.Quotient.mk b
    rw [Submodule.Quotient.eq]
    change SmoothRep.hom g (a - b) = 0
    rw [map_sub, hab', sub_self]
  have hNk : Nk.toSubmodule ≤ LinearMap.ker (SmoothRep.hom (incl ≫ π)).toLinearMap := by
    intro y hy
    change SmoothRep.hom π (SmoothRep.hom incl y) = 0
    exact (Submodule.Quotient.mk_eq_zero N.toSubmodule).mpr ⟨⟨y, hy⟩, rfl⟩
  let i : A ⟶ Q := blockQuotientLift Nk (incl ≫ π) hNk
  have hex : LinearMap.range (SmoothRep.hom i).toLinearMap =
      LinearMap.ker (SmoothRep.hom εbar).toLinearMap := by
    ext q
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨y, rfl⟩ := SmoothRep.mkQ_surjective _ Nk a
      exact y.2
    · intro hq
      obtain ⟨w, rfl⟩ := SmoothRep.mkQ_surjective F N q
      exact ⟨SmoothRep.hom (SmoothRep.mkQ _ Nk) ⟨w, hq⟩, rfl⟩
  have hA : InTwistBlock (Plancherel.unramifiedCharacters
      (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ A :=
    InTwistBlock.of_isSubquotient hX' (SmoothRep.IsSubrepresentation.isSubquotient ⟨gbar, hgbar⟩)
  have hQ : InTwistBlock (Plancherel.unramifiedCharacters
      (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ Q :=
    InTwistBlock.of_exact i εbar hex hA hX
  obtain ⟨g', hg'⟩ :=
    leviCounit_factor_of_inTwistBlock.{u, v} hG p l r hp hl hr hmul ρ hw hsc hX hQ π
  have hπ : SmoothRep.hom π (SmoothRep.hom incl x) = 0 := by
    rw [hg']
    change SmoothRep.hom g' (SmoothRep.hom ε (SmoothRep.hom incl x)) = 0
    rw [show SmoothRep.hom ε (SmoothRep.hom incl x) = 0 from x.2, map_zero]
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero N.toSubmodule).mp hπ
  have hyx : SmoothRep.hom (SmoothRep.kernelι g) y = x :=
    SmoothRep.subtype_injective _ _ hy
  rw [← hyx]
  exact y.2

include hG hw hsc in
/-- The counit input of essential surjectivity: for `X` in the twist block, every map
`ε : r_P i_P X → X` given by evaluation at `1` is surjective, and every map from its kernel
to an object of the block is zero. Such an `ε` is the counit (`leviCounit_eq_of_mk`). -/
theorem leviCounit_blockInput :
    letI := leviPointTopology l hl
    ∀ X : SmoothRep.{0, u, max u v} ℂ (rationalPoints M),
      InTwistBlock (Plancherel.unramifiedCharacters
        (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul)) ρ X →
      ∀ ε : (leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj
          ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X) ⟶ X,
        (∀ f : (leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X,
          SmoothRep.hom ε (Jacquet.Localization.mk
              ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X).representation
              (pointImage (r ≫ p)) 1 f) =
            Induction.eval (pointImage p)
              (inducingRepresentation
                (isSemidirectDecomposition_pointImage p l r hp.isClosedSubgroup hr hmul)
                (isClosed_pointImage_comp p r hp.isClosedSubgroup hr.1.isClosedSubgroup)
                (SmoothRep.pullback (leviPointsEquiv p l hp hl).symm X)) f 1) →
        Function.Surjective (SmoothRep.hom ε) ∧
          ∀ X' : SmoothRep.{0, u, max u v} ℂ (rationalPoints M),
            InTwistBlock (Plancherel.unramifiedCharacters
              (fun χ : rationalCharacters M => (Plancherel.rationalNormCharacters M χ).toMul))
              ρ X' →
            ∀ (g : SmoothRep.kernel ε ⟶ X') (x : SmoothRep.kernel ε),
              SmoothRep.hom g x = 0 := by
  let := leviPointTopology l hl
  intro X hX ε hε
  obtain rfl := leviCounit_eq_of_mk.{u, v} hG p l r hp hl hr hmul ε hε
  exact ⟨leviCounit_surjective.{u, v} hG p l r hp hl hr hmul X, fun X' hX' g x =>
    leviCounit_kernel_hom_eq_zero.{u, v} hG p l r hp hl hr hmul ρ hw hsc hX hX' g x⟩

end Main

end Langlands.Aubert.General.RepresentedParabolic

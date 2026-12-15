import Langlands.Representation.RealReductive.Vogan.PairModuleAdjointExistence
import Langlands.Representation.RealReductive.Vogan.CoinductionZeroCohomology
import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite

/-! # Existence of derived right adjoint values for small pairs -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type} [Group K] [TopologicalSpace K] [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair K L}
  {K' L' : Type} [Group K'] [TopologicalSpace K'] [LieRing L'] [LieAlgebra ℂ L']
  {Q : HarishChandraPair K' L'}

namespace ModuleRep
private abbrev factor (Y : ModuleRep.{0,0,0} P) (S : Submodule ℂ Y.Space)
    (hK : ∀ k, S ≤ S.comap (Y.groupAction k)) (hL : ∀ X, S ≤ S.comap (Y.lieAction X)) :
    ModuleRep.{0,0,0} P where
  Space := Y.Space ⧸ S
  groupAction := Y.groupAction.quotient S hK
  lieAction := quotientLieAction Y.lieAction S hL
  isGKModule := isGKModule_quotient P Y.isGKModule S hK hL

private theorem step (X : ModuleRep.{0,0,0} P) :
    ∃ (I Y : ModuleRep.{0,0,0} P) (j : X.Space →ₗ[ℂ] I.Space) (p : I.Space →ₗ[ℂ] Y.Space),
      I.IsInjective ∧ X.Intertwines I j ∧ I.Intertwines Y p ∧ Function.Injective j ∧
      Function.Surjective p ∧ LinearMap.range j = LinearMap.ker p := by
  obtain ⟨I,j,hI,hj,hi⟩ := injectiveEmbedding X
  let S := LinearMap.range j
  have hK : ∀ k, S ≤ S.comap (I.groupAction k) := by
    rintro k _ ⟨x,rfl⟩
    exact ⟨_,hj.1 k x⟩
  have hL : ∀ A, S ≤ S.comap (I.lieAction A) := by
    rintro A _ ⟨x,rfl⟩
    exact ⟨_,hj.2 A x⟩
  exact ⟨I,factor I S hK hL,j,S.mkQ,hI,hj,⟨fun _ _ => rfl,fun _ _ => rfl⟩,hi,
    S.mkQ_surjective,S.ker_mkQ.symm⟩
end ModuleRep

namespace ModuleCochainComplex
/-- Small pair modules have injective resolutions in their own universe. -/
def ResolutionExistence (D : ModuleRep.{0,0,0} P) : Prop :=
  ∃ I : ModuleCochainComplex.{0,0,0} P, I.IsInjectiveResolution D

theorem resolutionExistence (D : ModuleRep.{0,0,0} P) : ResolutionExistence D := by
  choose I Y j p h using fun X : ModuleRep.{0,0,0} P => ModuleRep.step X
  let A : ℕ → ModuleRep.{0,0,0} P := Nat.rec (motive := fun _ => ModuleRep.{0,0,0} P) D (fun _ X => Y X)
  let d (n : ℕ) : (I (A n)).Space →ₗ[ℂ] (I (A (n+1))).Space := (j (A (n+1))).comp (p (A n))
  have exactK (n : ℕ) : LinearMap.range (j (A n)) = LinearMap.ker (d n) := by
    rw [(h (A n)).2.2.2.2.2]
    ext x
    exact ⟨fun hx => by change j (A (n+1)) (p (A n) x) = 0; rw [LinearMap.mem_ker.mp hx,map_zero],
      fun hx => (h (A (n+1))).2.2.2.1 ((LinearMap.mem_ker.mp hx).trans (map_zero (j (A (n+1)))).symm)⟩
  have exactR (n : ℕ) : LinearMap.range (d n) = LinearMap.ker (d (n+1)) := by
    refine Eq.trans ?_ (exactK (n+1))
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨p (A n) y,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := (h (A n)).2.2.2.2.1 y
      exact ⟨z,rfl⟩
  refine ⟨⟨fun n => I (A n),d,fun n => ((h (A (n+1))).2.1).comp (h (A n)).2.2.1,?_⟩,
    fun n => (h (A n)).1,j D,(h D).2.1,(h D).2.2.2.1,exactK 0,exactR⟩
  intro n
  apply LinearMap.ext
  intro x
  exact LinearMap.mem_ker.mp (show d n x ∈ LinearMap.ker (d (n+1)) from (exactR n).le ⟨x,rfl⟩)

/-- A geometric restriction admits a termwise right adjoint on complexes. -/
theorem rightAdjointComplex_exists (i : P.RelativePairHom Q) (hi : i.IsGeometric)
    (I : ModuleCochainComplex.{0,0,0} P) :
    ∃ J : ModuleCochainComplex.{0,0,0} Q, IsRightAdjointComplex i I J := by
  choose T e he using fun n => ModuleRep.rightAdjointExistence i (I.term n) hi
  have hd (n : ℕ) : ∃ g : (T n).Space →ₗ[ℂ] (T (n+1)).Space,
      (T n).Intertwines (T (n+1)) g ∧ (e (n+1)).comp g = (I.d n).comp (e n) := by
    apply ExistsUnique.exists
    apply (he (n+1)).2.2.2
    · intro k x
      exact (congrArg (I.d n) ((he n).2.1 k x)).trans ((I.d_intertwines n).1 k (e n x))
    · intro X x
      exact (congrArg (I.d n) ((he n).2.2.1 X x)).trans ((I.d_intertwines n).2 X (e n x))
  choose d h using hd
  refine ⟨⟨T,d,fun n => (h n).1,?_⟩,e,he,fun n => (h n).2⟩
  intro n
  apply ((he (n+2)).2.2.2 (T n) 0 (by simp) (by simp)).unique _
    ⟨ModuleRep.intertwines_zero _ _,LinearMap.comp_zero _⟩
  refine ⟨(h (n+1)).1.comp (h n).1,?_⟩
  rw [← LinearMap.comp_assoc,(h (n+1)).2,LinearMap.comp_assoc,(h n).2,
    ← LinearMap.comp_assoc,I.d_comp_d,LinearMap.zero_comp]

/-- Take the quotient of the kernel module by its boundary subspace. -/
theorem cohomology_exists (J : ModuleCochainComplex.{0,0,0} P) (n : ℕ) :
    ∃ H : ModuleRep.{0,0,0} P, J.IsCohomology n H := by
  let T := ModuleRep.kerModule (J.d_intertwines n)
  let S := (J.boundaries n).comap (LinearMap.ker (J.d n)).subtype
  have hK : ∀ k, S ≤ S.comap (T.groupAction k) := by
    intro k x hx
    change (J.term n).groupAction k x.val ∈ J.boundaries n
    change x.val ∈ J.boundaries n at hx
    cases n with
    | zero => rw [boundaries,Submodule.mem_bot] at hx; rw [hx,map_zero]; exact Submodule.zero_mem _
    | succ m =>
      obtain ⟨y,hy⟩ := hx
      exact ⟨_,((J.d_intertwines m).1 k y).trans (congrArg _ hy)⟩
  have hL : ∀ X, S ≤ S.comap (T.lieAction X) := by
    intro X x hx
    change (J.term n).lieAction X x.val ∈ J.boundaries n
    change x.val ∈ J.boundaries n at hx
    cases n with
    | zero => rw [boundaries,Submodule.mem_bot] at hx; rw [hx,map_zero]; exact Submodule.zero_mem _
    | succ m =>
      obtain ⟨y,hy⟩ := hx
      exact ⟨_,((J.d_intertwines m).2 X y).trans (congrArg _ hy)⟩
  exact ⟨ModuleRep.factor T S hK hL,S.mkQ,S.mkQ_surjective,S.ker_mkQ,
    fun k x => ⟨(T.groupAction k x).property,rfl⟩,fun X x => ⟨(T.lieAction X x).property,rfl⟩⟩
end ModuleCochainComplex

/-- Existence in every degree, without a nonvanishing assertion. -/
def DerivedRightAdjointExistence (i : P.RelativePairHom Q) (n : ℕ) (D : ModuleRep.{0,0,0} P) : Prop :=
  i.IsGeometric → ∃ H : ModuleRep.{0,0,0} Q, IsDerivedRightAdjointValue i n D H

theorem derivedRightAdjointExistence (i : P.RelativePairHom Q) (n : ℕ) (D : ModuleRep.{0,0,0} P) :
    DerivedRightAdjointExistence i n D := by
  intro hi
  obtain ⟨I,hI⟩ := ModuleCochainComplex.resolutionExistence D
  obtain ⟨J,hJ⟩ := ModuleCochainComplex.rightAdjointComplex_exists i hi I
  obtain ⟨H,hH⟩ := J.cohomology_exists n
  exact ⟨H,I,J,hI,hJ,hH⟩

#check ModuleCochainComplex.ResolutionExistence
#check DerivedRightAdjointExistence
end Langlands.Archimedean.HarishChandraPair

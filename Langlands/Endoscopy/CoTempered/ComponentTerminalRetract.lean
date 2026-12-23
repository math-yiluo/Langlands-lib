import Langlands.Endoscopy.CoTempered.ComponentSingle
import Langlands.Representation.Aubert.General.SharpAction
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof

/-! # Exact terminal complexes on the summands of an induction -/

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
universe g i r j z

namespace Langlands.Endoscopy.CoTempered.ComponentEuler.ExactTerminal
open Langlands.Aubert.Twisted Langlands.Aubert.General Langlands.Endoscopy.Classification

section
variable {G : Type g} [Group G] [TopologicalSpace G]
    {K : Subgroup G} [LocallyCompactSpace K] [NonarchimedeanGroup K]
    {D : IndexTwo K} {ι : Type i} [Fintype ι] [LinearOrder ι]
    {C : IndexTwo.TerminalData D ι} {A B : SmoothRep.{0,g,max g r} ℂ G} {m : ℕ}

local notation "res" => SmoothRep.restrictSubgroup K
local notation "dm" => Complex.degreeMap C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono
local notation "diff" => Complex.differential C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono
local notation "bd" => Complex.boundary C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono

/-- A retract after restriction already preserves the exactness, vanishing
and admissibility used by the twisted Euler formula. -/
theorem retract (E : ExactTerminal C A m) (f : res B ⟶ res A) (p : res A ⟶ res B)
    (ret : f ≫ p = 𝟙 (res B)) : ExactTerminal C B m := by
  have left (k : ℕ) : Function.LeftInverse (dm p k) (dm f k) := by
    intro x
    have h := Complex.degreeMap_comp C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono f p k
    rw [ret, Complex.degreeMap_id] at h
    exact LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h.symm) x
  refine ⟨fun k => isAdmissible_of_injective (dm f k) (left k).injective (E.degrees k), ?_, ?_, ?_⟩
  · intro k hk
    apply le_antisymm
    · intro x hx
      have hx' : diff (res B) k x = 0 := hx
      have hi : dm f k x ∈ bd (res A) k := by
        rw [← E.exact_below k hk]
        change diff (res A) k (dm f k x) = 0
        rw [← Complex.degreeMap_differential_apply, hx', map_zero]
      have hp : dm p k (dm f k x) ∈ bd (res B) k :=
        Complex.boundary_map_le C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono p k hi
      rwa [left k x] at hp
    · intro x hx
      exact Complex.differential_of_boundary C.P C.M C.U C.dec C.closed C.unimod C.anti C.mono
        (res B) k hx
  · intro s hs
    let := E.vanish s hs
    have h := Complex.termMap_comp C.P C.M C.U C.dec C.closed f p s
    rw [ret, Complex.termMap_id] at h
    have inj : Function.LeftInverse (Complex.termMap C.P C.M C.U C.dec C.closed p s)
        (Complex.termMap C.P C.M C.U C.dec C.closed f s) := fun x =>
      LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h.symm) x
    exact Function.Injective.subsingleton inj.injective
  · refine isAdmissible_of_injective (SmoothRep.hom ((C.connected m).map f)) ?_ E.terminal
    apply Function.LeftInverse.injective (g := SmoothRep.hom ((C.connected m).map p))
    intro x
    have h := (C.connected m).map_comp f p
    rw [ret, (C.connected m).map_id] at h
    exact DFunLike.congr_fun (congrArg SmoothRep.hom h.symm) x

end

section
variable {G : Type g} [Group G] [TopologicalSpace G]
    {V : Type (max g r)} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ G V}
    {J : Type j} [Fintype J] {U : J → Type z} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] {τ : ∀ i, Representation ℂ G (U i)} (S : Summands σ τ)
    {L : LocalGroup.{g}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] {D : IndexTwo L.identity.toSubgroup}
    {ι : Type i} [Fintype ι] [LinearOrder ι] {C : IndexTwo.TerminalData D ι}
    {b : L.X ≃ₜ* G} {hs : IsSmooth σ} {m : ℕ}

/-- Inclusion and projection on a transported full summand, with the
retraction identity in the smooth category. -/
def summandRetract (hs : IsSmooth σ)
    (i : J) (B : SmoothRep.{0,g,max g r} ℂ L.X)
    (src : Representation.Equiv ((τ i).comp b.toMonoidHom) B.representation) :
    let A := SmoothRep.pullback b (SmoothRep.of σ hs)
    Σ f : B ⟶ A, { p : A ⟶ B // f ≫ p = 𝟙 B } := by
  dsimp only
  let A := SmoothRep.pullback b (SmoothRep.of σ hs)
  let u : Representation.IntertwiningMap ((τ i).comp b.toMonoidHom) A.representation :=
    ⟨(S.inc i).toLinearMap, fun x => (S.inc i).isIntertwining' (b x)⟩
  let v : Representation.IntertwiningMap A.representation ((τ i).comp b.toMonoidHom) :=
    ⟨(S.proj i).toLinearMap, fun x => (S.proj i).isIntertwining' (b x)⟩
  let f : B ⟶ A := SmoothRep.ofHom (u.comp src.symm.toIntertwiningMap)
  let p : A ⟶ B := SmoothRep.ofHom (src.toIntertwiningMap.comp v)
  have ret : f ≫ p = 𝟙 B := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply DFunLike.ext
    intro x
    change src (S.proj i (S.inc i (src.symm x))) = x
    rw [S.retract, Representation.Equiv.apply_symm_apply]
  exact ⟨f,p,ret⟩

include S in
/-- Pass from the old induction to any specified model of a summand. -/
theorem summand (E : ExactTerminal C (SmoothRep.pullback b (SmoothRep.of σ hs)) m)
    (i : J) (B : SmoothRep.{0,g,max g r} ℂ L.X)
    (src : Representation.Equiv ((τ i).comp b.toMonoidHom) B.representation) :
    ExactTerminal C B m := by
  obtain ⟨f,p,ret⟩ := summandRetract S hs i B (b := b) src
  let F := SmoothRep.restrictSubgroupFunctor L.identity.toSubgroup
  have h := F.map_comp f p
  rw [ret, F.map_id] at h
  exact E.retract (F.map f) (F.map p) h.symm

end
end Langlands.Endoscopy.CoTempered.ComponentEuler.ExactTerminal

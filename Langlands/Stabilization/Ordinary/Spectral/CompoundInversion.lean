import Langlands.Stabilization.Ordinary.Spectral.LocalInversion
import Langlands.Stabilization.Ordinary.Spectral.CompoundResidual

/-! Local inversion of the full translated sums at the upper endpoint of descent. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 300000

open Filter Finset Langlands.TraceFormula.Ordinary Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.WeightedCharacters
open scoped Classical Topology

namespace Langlands.Stabilization.Ordinary.Spectral

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe u v w k r i a b c d e y n p q t x l z
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi}

namespace CompoundDescent.Partial

variable {σ : Type p} [Fintype σ] {A : Tests.{u,v}} {R : Set (σ → ℂ)}
    {Q : PlaceComparison.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x} A R}
    {T : CompoundDescent D M Q} (P : T.Partial)

/-- Every omitted translate is the sole missing term, with coefficient one. -/
def PrincipalGap : Prop := ∀ j ∉ P.known,
  univ \ P.known = {j} ∧ (Q.D.P.G j).weight Q.D.P.M = 1

variable (hr : (0 : σ → ℂ) ∈ closure R)
    (he : ∀ᶠ z in 𝓝[R] 0, Q.LocalEquality z)

include he in
theorem missing_limit (hg : P.PrincipalGap) {j : ↥Q.D.P.S} (hj : j ∉ P.known)
    (f : L.Tests (T.index Q.g)) :
    Tendsto (fun z => T.branch j z f) (𝓝[R] 0) (𝓝 (P.residual f)) := by
  refine ((T.endoscopic_limit_of_local he f).sub (P.proper_limit f)).congr' ?_
  refine Eventually.of_forall fun z => ?_
  have hs := sum_sdiff_eq_sub (subset_univ P.known)
    (f := fun s => (Q.D.P.G s).weight Q.D.P.M * T.branch s z f)
  rw [(hg j hj).1, sum_singleton, (hg j hj).2, one_mul] at hs
  exact hs.symm

include hr he in
theorem exists_full (hg : P.PrincipalGap) :
    ∃ U : T.Partial, U.known = univ ∧ ∀ j ∈ P.known, U.stable j = P.stable j := by
  have build (j : ↥Q.D.P.S) : ∃ s : (Q.D.B j).Q →ₗ[ℂ] ℂ,
      (j ∈ P.known → s = P.stable j) ∧
      ∀ f, Tendsto (fun z => T.branch j z f) (𝓝[R] 0) (𝓝 (s (T.transfer j f))) := by
    by_cases hj : j ∈ P.known
    · exact ⟨P.stable j, fun _ => rfl, P.limit j hj⟩
    have : (𝓝[R] (0 : σ → ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr
    have hk (f) (hf : T.transfer j f = 0) : P.residual f = 0 := by
      refine tendsto_nhds_unique (P.missing_limit he hg hj f) ?_
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun z => (T.branch_zero j z hf).symm)
    obtain ⟨s,hs⟩ := (T.transfer j).rangeRestrict.exists_rightInverse_of_surjective
      (T.transfer j).range_rangeRestrict
    obtain ⟨r,hrow⟩ := (P.residual.comp s).exists_extend
    refine ⟨r, fun h => (hj h).elim, fun f => ?_⟩
    have hcomp : r (T.transfer j f) = P.residual f := by
      have hval : T.transfer j (s ((T.transfer j).rangeRestrict f)) = T.transfer j f :=
        congrArg Subtype.val (DFunLike.congr_fun hs ((T.transfer j).rangeRestrict f))
      refine (DFunLike.congr_fun hrow ((T.transfer j).rangeRestrict f)).trans ?_
      change P.residual (s ((T.transfer j).rangeRestrict f)) = _
      rw [← sub_eq_zero, ← map_sub]
      exact hk _ (by rw [map_sub, hval, sub_self])
    rw [hcomp]
    exact P.missing_limit he hg hj f
  choose s hkeep hlim using build
  exact ⟨⟨univ,s,fun j _ => hlim j⟩, rfl, hkeep⟩

omit [Fintype σ] in
include hr in
theorem unique_on_transfer (U : T.Partial) {j : ↥Q.D.P.S} (hj : j ∈ P.known)
    (hu : j ∈ U.known) (f : L.Tests (T.index Q.g)) :
    P.stable j (T.transfer j f) = U.stable j (T.transfer j f) := by
  have : (𝓝[R] (0 : σ → ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr
  exact tendsto_nhds_unique (P.limit j hj f) (U.limit j hu f)

include hr he in
theorem full_eq (hall : P.known = univ) : P.proper = T.row Q.g := by
  have : (𝓝[R] (0 : σ → ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr
  refine LinearMap.ext fun f => tendsto_nhds_unique ?_ (T.endoscopic_limit_of_local he f)
  have h := P.proper_limit f
  rw [hall] at h
  exact h

end CompoundDescent.Partial

/-- One choice of local inducing datum, with the comparison at every Levi
between the inducing Levi and the ambient group. -/
structure CompoundBranch (D : L.CharacterData.{0,l}) (M : S.Levi) where
  σ : Type p
  [finite : Fintype σ]
  A : Tests.{u,v}
  regular : Set (σ → ℂ)
  near : (0 : σ → ℂ) ∈ closure regular
  Q : PlaceComparison.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x} A regular
  T : CompoundDescent D M Q
  P : T.Partial
  gap : P.PrincipalGap
  compare : ∀ᶠ z in 𝓝[regular] 0, Q.LocalEquality z

attribute [instance] CompoundBranch.finite

namespace CompoundBranch

def ofUnitary {σ : Type p} [Fintype σ] {A : Tests.{u,v}} {R : Set (σ → ℂ)}
    {Q : PlaceComparison.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x} A R}
    {T : CompoundDescent D M Q} (P : T.Partial) (hg : P.PrincipalGap)
    (hr : (0 : σ → ℂ) ∈ closure R) (hu : Q.UnitaryCentre) :
    CompoundBranch.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x,l} D M where
  σ := σ
  A := A
  regular := R
  near := hr
  Q := Q
  T := T
  P := P
  gap := hg
  compare := by
    have he := (semiGlobalTransfer.1 Q).2 hu
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with z hz h
    exact h hz

variable (C : CompoundBranch D M)

def bottom : C.Q.Γ := (C.T.covers M le_rfl).choose

theorem bottom_eq : C.T.index C.bottom = M := (C.T.covers M le_rfl).choose_spec

def move {N N' : S.Levi} (h : N = N') : L.Tests N' →ₗ[ℂ] L.Tests N := by
  subst N'
  exact LinearMap.id

private theorem move_apply {K N : S.Levi} (h : K = N) (ρ : L.Rep M) (f : L.Tests N) :
    invariantCharacterOn D K M ρ (move h f) = invariantCharacterOn D N M ρ f := by
  subst N
  rfl

def inducing (f : L.Tests M) (z : C.σ → ℂ) : ℂ :=
  C.Q.I₀ z C.bottom ((C.Q.B C.bottom).classOf
    (C.T.test C.bottom (move C.bottom_eq f)))

theorem inducing_limit (f : L.Tests M) :
    Tendsto (C.inducing f) (𝓝[C.regular] 0)
      (𝓝 (∑ ρ ∈ C.T.delta.support, C.T.delta ρ * D.ordinary M ρ f)) := by
  have h := C.T.invariant_limit C.bottom (move C.bottom_eq f)
  rw [C.T.row_apply] at h
  simp only [move_apply, invariantCharacterOn_self] at h
  exact h

def full : C.T.Partial := (C.P.exists_full C.near C.compare C.gap).choose

theorem full_known : C.full.known = univ :=
  (C.P.exists_full C.near C.compare C.gap).choose_spec.1

theorem full_preserves (j) (hj : j ∈ C.P.known) : C.full.stable j = C.P.stable j :=
  (C.P.exists_full C.near C.compare C.gap).choose_spec.2 j hj

/-- The full sum of transferred stable forms on the ambient tests. -/
def transferred : L.Tests S.ambient →ₗ[ℂ] ℂ :=
  C.full.proper.comp (move C.T.ambient)

theorem transferred_eq (f : L.Tests S.ambient) :
    C.transferred f = ∑ ρ ∈ C.T.delta.support, C.T.delta ρ * invariantCharacter D M ρ f := by
  rw [transferred, LinearMap.comp_apply, C.full.full_eq C.near C.compare C.full_known,
    C.T.row_apply]
  exact sum_congr rfl fun ρ _ => congrArg (C.T.delta ρ * ·) (move_apply C.T.ambient ρ f)

end CompoundBranch

/-- The detecting tests and stable limits on the inducing Levi use the
same local rows that enter the upper comparison. -/
structure CompoundInversion (D : L.CharacterData.{0,l}) (M : S.Levi) (π : L.Rep M) where
  J : Type z
  [finite : Fintype J]
  branch : J → CompoundBranch.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x,l} D M
  source : Tests.{u,v}
  test : L.Tests M →ₗ[ℂ] source.Test
  target : J → Tests.{u,v}
  matching : ∀ j, Matching source (target j)
  stable : ∀ j, (target j).Q →ₗ[ℂ] ℂ
  initial : ∀ j f, ∃ g : (target j).Test,
    (∀ h : (matching j).regular, (target j).orbital h.val g = (matching j).row h (test f)) ∧
    Tendsto ((branch j).inducing f) (𝓝[(branch j).regular] 0)
      (𝓝 (stable j ((target j).classOf g)))
  detects : ∀ f, (∀ j, ∃ g : (target j).Test,
    (∀ h : (matching j).regular, (target j).orbital h.val g = (matching j).row h (test f)) ∧
    stable j ((target j).classOf g) = 0) → D.ordinary M π f = 0

attribute [instance] CompoundInversion.finite

namespace CompoundInversion

variable {π : L.Rep M} (C : CompoundInversion D M π)

def localRows : LocalInversion D M π where
  J := C.J
  source := C.source
  test := C.test
  target := C.target
  matching := C.matching
  stable := C.stable
  delta j := (C.branch j).T.delta
  ordinary j f := by
    have : (𝓝[(C.branch j).regular] (0 : (C.branch j).σ → ℂ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (C.branch j).near
    obtain ⟨g,hm,ht⟩ := C.initial j f
    exact ⟨g,hm,tendsto_nhds_unique ht ((C.branch j).inducing_limit f)⟩
  detects := C.detects

/-- The endoscopic value defined by inversion from the translated sums. -/
def endoscopic : L.Tests S.ambient →ₗ[ℂ] ℂ :=
  C.localRows.inverse.comp (LinearMap.pi fun j => (C.branch j).transferred)

variable {ι : Type*} (K : ι → LevelKernel (D.measures M))
    (H : KernelAlgebra (fun i => (K i).kernel))

include H in
theorem endoscopic_eq (f : L.Tests S.ambient) :
    C.endoscopic f = invariantCharacter D M π f := by
  refine Eq.trans ?_ (C.localRows.recover K H (fun ρ => invariantCharacter D M ρ f))
  exact congrArg C.localRows.inverse (funext fun j => (C.branch j).transferred_eq f)

include H in
theorem independent (C' : CompoundInversion D M π) : C.endoscopic = C'.endoscopic :=
  LinearMap.ext fun f => (C.endoscopic_eq K H f).trans (C'.endoscopic_eq K H f).symm

end CompoundInversion

theorem CompoundBranch.endoscopic_expansion (C : CompoundBranch D M)
    (I : ∀ ρ : ↥C.T.delta.support, CompoundInversion D M ρ.val)
    {ι : Type*} (K : ι → LevelKernel (D.measures M))
    (H : KernelAlgebra (fun i => (K i).kernel)) (f : L.Tests S.ambient) :
    C.transferred f =
      ∑ ρ : ↥C.T.delta.support, C.T.delta ρ.val * (I ρ).endoscopic f := by
  rw [C.transferred_eq]
  simp only [CompoundInversion.endoscopic_eq _ K H]
  exact (sum_attach C.T.delta.support (fun ρ => C.T.delta ρ * invariantCharacter D M ρ f)).symm

end Langlands.Stabilization.Ordinary.Spectral

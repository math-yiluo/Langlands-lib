import Langlands.TraceFormula.Ordinary.LevelExpansion
import Langlands.Stabilization.Local.WeightedCharacters.SemiGlobalTransferProof

/-! The regular limit of the semi-global transfer on ordinary unitary level tests. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 100000

open Filter Finset Langlands.TraceFormula.Ordinary Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.WeightedCharacters
open scoped Classical Topology

namespace Langlands.Stabilization.Ordinary.Spectral

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe u v w k r i a b c d e y n p q t x m l
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} (D : L.CharacterData.{m,l}) (M : S.Levi)
    {σ : Type p} {A : Tests.{u,v}} {R : Set (σ → ℂ)}
    (Q : PlaceComparison.{u,v,w,k,r,i,a,b,c,d,e,y,n,p,q,t,x} A R)

/-- A comparison at the level of the non-invariant weighted characters.
The lower tests are matched only in the orbital quotients. -/
structure CompoundDescent where
  index : Q.Γ ↪o S.Levi
  above : ∀ g, M ≤ index g
  covers : ∀ K, M ≤ K → K ∈ Set.range index
  ambient : index Q.g = S.ambient
  test : ∀ g, L.Tests (index g) →ₗ[ℂ] (Q.B g).Test
  lower : ∀ g h (hg : h < g) f, Q.C.cφ h g (test g f) =
    (Q.B h).classOf (test h (D.lift (index g) (index h) (index.lt_iff_lt.mpr hg) f))
  delta : L.Rep.{m} M →₀ ℂ
  weighted : ∀ g f, Tendsto (fun z => Q.J₀ z g (test g f)) (𝓝[R] 0)
    (𝓝 (∑ π ∈ delta.support, delta π * D.weighted (index g) M (above g) π f))

namespace CompoundDescent

variable {D M Q} (T : CompoundDescent D M Q)

/-- The unitary part of the row transform on the ordinary level. -/
def row (g : Q.Γ) : L.Tests (T.index g) →ₗ[ℂ] ℂ :=
  ∑ π ∈ T.delta.support, T.delta π • invariantCharacterLinear D (T.index g) M π

theorem row_apply (g : Q.Γ) (f : L.Tests (T.index g)) :
    T.row g f = ∑ π ∈ T.delta.support, T.delta π * invariantCharacterOn D (T.index g) M π f := by
  simp only [row, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

private def subterm (g : Q.Γ) (f : L.Tests (T.index g)) (π : L.Rep M) (K : S.Levi) : ℂ :=
  if hk : K < T.index g then invariantCharacterOn D K M π (D.lift (T.index g) K hk f) else 0

private theorem overgroups (g : Q.Γ) (f : L.Tests (T.index g)) (π : L.Rep M) :
    (∑ K, T.subterm g f π K) =
      ∑ h ∈ univ.filter (· < g), T.subterm g f π (T.index h) := by
  symm
  refine (sum_map (univ.filter (· < g)) T.index.toEmbedding (T.subterm g f π)).symm.trans ?_
  refine sum_subset (subset_univ _) fun K _ hn => ?_
  unfold subterm
  split
  · rename_i hk
    refine invariantCharacterOn_zero D _ _ (fun hm => hn ?_) _ _
    obtain ⟨h,rfl⟩ := T.covers K hm
    exact mem_map.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,T.index.lt_iff_lt.mp hk⟩,rfl⟩
  · rfl

private theorem row_eq (g : Q.Γ) (f : L.Tests (T.index g)) :
    T.row g f =
      (∑ π ∈ T.delta.support, T.delta π * D.weighted (T.index g) M (T.above g) π f) -
      ∑ h ∈ univ.filter (· < g), ∑ π ∈ T.delta.support,
        T.delta π * T.subterm g f π (T.index h) := by
  rw [T.row_apply, sum_comm (s := univ.filter (· < g)), ← sum_sub_distrib]
  refine sum_congr rfl fun π _ => ?_
  rw [← mul_sum, ← T.overgroups, ← mul_sub, invariantCharacterOn_eq D _ _ (T.above g)]
  rfl

theorem invariant_limit (g : Q.Γ) (f : L.Tests (T.index g)) :
    Tendsto (fun z => Q.I₀ z g ((Q.B g).classOf (T.test g f))) (𝓝[R] 0) (𝓝 (T.row g f)) := by
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    rw [T.row_eq]
    have hs : Tendsto (fun z => ∑ h ∈ univ.filter (· < g),
        Q.I₀ z h (Q.C.cφ h g (T.test g f))) (𝓝[R] 0)
        (𝓝 (∑ h ∈ univ.filter (· < g), ∑ π ∈ T.delta.support,
          T.delta π * T.subterm g f π (T.index h))) := by
      refine tendsto_finsetSum _ fun h hh => ?_
      have hg : h < g := (mem_filter.mp hh).2
      have hk := T.index.lt_iff_lt.mpr hg
      simp only [T.lower g h hg, subterm, dite_eq_left hk]
      rw [← T.row_apply]
      exact ih h hg _
    refine ((T.weighted g f).sub hs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (Q.recGlobal z hz g (T.test g f)).symm

def input : L.Tests (T.index Q.g) →ₗ[ℂ] A.Q :=
  Q.src.symm.toLinearMap.comp (((Q.B Q.g).classOf).comp (T.test Q.g))

theorem ordinary_limit (f : L.Tests (T.index Q.g)) :
    Tendsto (fun z => Q.ordinary z (T.input f)) (𝓝[R] 0) (𝓝 (T.row Q.g f)) := by
  simpa only [PlaceComparison.ordinary, input, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using T.invariant_limit Q.g f

variable [Fintype σ]

theorem endoscopic_limit_of_local (he : ∀ᶠ z in 𝓝[R] 0, Q.LocalEquality z)
    (f : L.Tests (T.index Q.g)) :
    Tendsto (fun z => Q.endoscopic z (T.input f)) (𝓝[R] 0) (𝓝 (T.row Q.g f)) := by
  refine (T.ordinary_limit f).congr' ?_
  filter_upwards [self_mem_nhdsWithin, he] with z hz hl
  exact congrFun ((semiGlobalTransfer.1 Q).1 z hz hl).symm _

theorem endoscopic_limit (hu : Q.UnitaryCentre) (f : L.Tests (T.index Q.g)) :
    Tendsto (fun z => Q.endoscopic z (T.input f)) (𝓝[R] 0) (𝓝 (T.row Q.g f)) := by
  apply T.endoscopic_limit_of_local _ f
  have hl := (semiGlobalTransfer.1 Q).2 hu
  filter_upwards [self_mem_nhdsWithin, hl.filter_mono nhdsWithin_le_nhds] with z hz h
  exact h hz

theorem extension (hu : Q.UnitaryCentre) (hr : (0 : σ → ℂ) ∈ closure R)
    (τ : A.Q →ₗ[ℂ] ℂ) (hτ : PlaceComparison.Extends R Q.endoscopic τ) :
    τ.comp T.input = T.row Q.g := by
  have : (𝓝[R] (0 : σ → ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr
  exact LinearMap.ext fun f => tendsto_nhds_unique (hτ (T.input f)) (T.endoscopic_limit hu f)

end CompoundDescent
end Langlands.Stabilization.Ordinary.Spectral

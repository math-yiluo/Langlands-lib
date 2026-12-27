import Langlands.Endoscopy.Classification.WordCharts
import Langlands.HarmonicAnalysis.RenardHomogeneousAveragingProof

/-! # Testing residual descent on cosets at the two Arthur elements -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis HarmonicAnalysis.HomogeneousFunctions.Renard ECR.Parabolic
open Packet Packet.BlockProjection
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o a l

namespace LocalGroup
variable (H : LocalGroup.{g})

/-- Below each compact open level in the identity component, one smaller
level suffices for all left cosets in that component. -/
def OnCosets (S : Set (SchwartzBruhat H.X)) : Prop :=
  ∀ U : OpenSubgroup H.X, U ≤ H.identity → IsCompact (U : Set H.X) →
    ∃ (V : OpenSubgroup H.X) (hv : IsCompact (V : Set H.X)), V ≤ U ∧
      ∀ a ∈ H.identity, cosetTest V hv a ∈ S

variable {H}

theorem coset_support {V : OpenSubgroup H.X} {a : H.X} (hv : IsCompact (V : Set H.X))
    (hV : V ≤ H.identity) (ha : a ∈ H.identity) :
    ∀ y, y ∉ H.identity → cosetTest V hv a y = 0 := by
  intro y hy
  apply cosetTest_apply_of_notMem
  rintro ⟨k,rfl⟩
  exact hy (H.identity.mul_mem ha (hV k.property))

/-- Linear tests on these indicators detect all identity-supported functions. -/
theorem onCosets_iff (S : Submodule ℂ (SchwartzBruhat H.X)) :
    H.OnCosets (S : Set (SchwartzBruhat H.X)) ↔ ∀ f : H.IdentityTest, f.val ∈ S := by
  constructor
  · intro h f
    obtain ⟨U,hu,hc,hi⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance H.X {f.val} H.identity
    obtain ⟨V,hv,hVU,ha⟩ := h U hu hc
    have hr : ∀ k : V, Hecke.TestFunction.rightTranslate (k : H.X) f.val = f.val :=
      fun k => Hecke.TestFunction.ext ((hi _ (Finset.mem_singleton_self f.val)).2 ⟨k,hVU k.property⟩)
    obtain ⟨n,a,c,_,_,hs,he⟩ :=
      Hecke.RenardTestDecomposition.rightInvariantExpansion H.X V hv f.val hr
    have mem (j : Fin n) : a j ∈ H.identity := by
      have hn : a j ∈ Function.support (f.val : H.X → ℂ) := by
        rw [hs]
        exact Set.mem_iUnion.mpr ⟨j,1,by simp⟩
      exact Classical.byContradiction fun h => hn (f.property _ h)
    let : LocallyCompactSpace H.identity.toSubgroup := H.identity.isClosed.locallyCompactSpace
    rw [expansion_eq H.identity.isClosed hv he]
    exact S.sum_mem fun j _ => S.smul_mem _ (ha (a j) (mem j))
  · intro h U hu hc
    exact ⟨U,hc,le_rfl,fun a ha => h ⟨_,coset_support hc hu ha⟩⟩

end LocalGroup

namespace PacketTable.ProperInduction
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K} (p : B.ProperInduction x)
    (D : B.Transfers.{u,v,w,i,g,max g r,o,a})

/-- A single linked tensor at the two actual Arthur elements. The matching
functions and identifications may depend on the pair of tests. -/
def ArthurPairs : Set p.TestPair :=
  let small := D.E p.residual (B.P p.residual).sArthur
  let large := D.E x (B.P x).sArthur
  {v | ∃ (A : GeneralLinearData.{u,v,w,l} B.C p.glBlocks)
    (F : Factors.{u,v,w,i,g,max (g+1) (r+1),o,a,g,l} A small large)
    (h : large.Tests) (k : small.Tests), large.Matches v.1 h ∧ small.Matches v.2 k ∧ F.Linked h k}

variable {p D}

private theorem support_arthur {x : Key K} (f : (B.group x).IdentityTest) :
    B.S.Support (B.P x) (B.P x).sArthur f.val :=
  fun _ => ⟨fun _ => f.property,fun hn => (hn (B.P x).det_sArthur).elim⟩

theorem UnmarkedPair.origin (hp : p.UnmarkedPair) {f : (B.group x).IdentityTest}
    {g : (B.group p.residual).IdentityTest}
    (h : (f.val,g.val) ∈ p.ArthurPairs.{u,v,w,i,g,r,o,a,l} D) :
    (f.val,g.val) ∈ p.OriginPairs.{u,v,w,i,g,r,o,a,l} D := by
  unfold ArthurPairs at h
  rw [← hp.arthur] at h
  obtain ⟨A,F,a,b,ha,hb,hl⟩ := h
  apply pure_mem (F := F) _ (support_arthur g) ha hb hl
  rw [hp.arthur]
  exact support_arthur f

namespace OriginChart
variable {T : B.GeneralLinear} {P : ParabolicModel (B.group x).X (p.Levi T)}
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]
    (C : p.OriginChart T P)
attribute [local instance] haar

/-- The graph map on the full test space, before imposing component support. -/
def graph : SchwartzBruhat (B.group x).X →ₗ[ℂ] p.TestPair :=
  LinearMap.id.prod (C.coords.descend (Character.distribution C.dg (p.glModel T)
    (p.glModel_admissible T)))

theorem graph_identity (f : (B.group x).IdentityTest) :
    C.graph f.val = (f.val,(C.residual f).val) := rfl

variable {C}

theorem spanned_iff_cosets : C.Spanned.{u,v,w,i,g,r,o,a,l} D ↔
    (B.group x).OnCosets (C.graph ⁻¹' ↑(Submodule.span ℂ (p.OriginPairs.{u,v,w,i,g,r,o,a,l} D))) :=
  (LocalGroup.onCosets_iff ((Submodule.span ℂ
    (p.OriginPairs.{u,v,w,i,g,r,o,a,l} D)).comap C.graph)).symm

/-- The indicator hypothesis uses ordinary matching of one tensor at each
Arthur element. Linearity is required only of descent. -/
theorem spanned_of_arthur (hp : p.UnmarkedPair)
    (matchCosets : (B.group x).OnCosets (C.graph ⁻¹' p.ArthurPairs.{u,v,w,i,g,r,o,a,l} D)) :
    C.Spanned.{u,v,w,i,g,r,o,a,l} D := by
  apply spanned_iff_cosets.mpr
  intro U hu hc
  obtain ⟨V,hv,hVU,ha⟩ := matchCosets U hu hc
  refine ⟨V,hv,hVU,fun a h => ?_⟩
  let f : (B.group x).IdentityTest := ⟨cosetTest V hv a,LocalGroup.coset_support hv (hVU.trans hu) h⟩
  exact Submodule.subset_span (hp.origin (f := f) (g := C.residual f) (ha a h))

end OriginChart
end PacketTable.ProperInduction
end Langlands.Endoscopy.Classification

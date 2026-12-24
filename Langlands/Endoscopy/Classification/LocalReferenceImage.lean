import Langlands.Endoscopy.Classification.LocalReferenceOrbits
import Langlands.Endoscopy.Classification.OrderedGradedImage

/-! # Projected stable classes in the comparison of packet tables -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet HarmonicAnalysis SimultaneousTransfer
open scoped Classical
universe u v w i g r o a b c d

/-- One elliptic coordinate of a simultaneous transfer system. -/
structure TransferCoordinate where
  F : Diagram.{b,c,d}
  m : F.Rows
  e : F.E
  image : NonarchimedeanStatement F m

namespace TransferCoordinate
variable (A : TransferCoordinate.{b,c,d})

abbrev stable := A.F.stable (A.F.top A.e)
abbrev projected := A.F.projected.map (LinearMap.proj A.e)

theorem forward (f : A.F.source.Test) :
    ∃ q ∈ A.projected, ∀ j : (A.m A.e).regular, A.stable.eval j.val q = (A.m A.e).row j f := by
  obtain ⟨T,hT,_,_,hr,_⟩ := A.image
  let y := T (A.F.source.classOf f)
  have hy : y ∈ A.F.projected := hr ▸ LinearMap.mem_range_self T _
  exact ⟨y A.e, Submodule.mem_map_of_mem hy, hT A.e f⟩

theorem backward {q : A.stable.Q} (hq : q ∈ A.projected) :
    ∃ f, ∀ j : (A.m A.e).regular, A.stable.eval j.val q = (A.m A.e).row j f := by
  obtain ⟨T,hT,_,_,hr,_⟩ := A.image
  obtain ⟨y,hy,rfl⟩ := hq
  rw [← hr] at hy
  obtain ⟨z,rfl⟩ := hy
  obtain ⟨f,rfl⟩ := A.F.source.kernel.mkQ_surjective z
  exact ⟨f,hT A.e f⟩

end TransferCoordinate

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : Packet.A (B.P x).I}

namespace Side
variable {M : Multiset B.C.Block} {p : B.Side x M} {I : Type g}
    {row : I → (B.group p.key).ConjugacyRow}

/-- Identify principal matching and the orbital values used in the
ordered equations in the coordinates of one factor. -/
structure PrincipalChart (p : B.Side x M) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (row : I → (B.group p.key).ConjugacyRow) where
  A : TransferCoordinate.{b,c,d}
  source : A.F.source.Test → {f : (D.L p.key).Coset → ℂ // (D.L p.key).test f}
  target : A.stable.Test → B.S.ConnectedTest p.factor.param.group
  realizes : ∀ f t, (D.L p.key).matching (D.L p.key).principal (source f)
    (p.atKey rfl (target t)) ↔
      ∀ j : (A.m A.e).regular, A.stable.orbital j.val t = (A.m A.e).row j f
  read : I → A.stable.Q →ₗ[ℂ] ℂ
  orbital : ∀ δ t, (B.group p.key).orbital (row δ) (p.atKey rfl (target t)).val =
    read δ (A.stable.classOf t)

theorem PrincipalChart.lift (C : PrincipalChart p D row) {q : C.A.stable.Q}
    (h : q ∈ C.A.projected) :
    ∃ t, p.PrincipalImage D t ∧
      ∀ δ, (B.group p.key).orbital (row δ) (p.atKey rfl t).val = C.read δ q := by
  obtain ⟨f,hf⟩ := C.A.backward h
  obtain ⟨t,rfl⟩ := C.A.stable.kernel.mkQ_surjective q
  exact ⟨C.target t, ⟨C.source f, (C.realizes f t).mpr hf⟩, fun δ => C.orbital δ t⟩

end Side

namespace Transfers

/-- The regular rows for an ordered comparison, with presentations in
three simultaneous transfer systems. -/
structure ReferenceChart (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I) where
  O : LocalGroup.OrderedOrbits (B.group x) (B.group (D.choice x s).pos.key)
    (B.group (D.choice x s).neg.key)
  realizes : ∀ f, B.S.Support (B.P x) s f → ∀ t, (D.E x s).Matches f t ↔
    O.Matches f (OrderedCuts.pair t)
  ambient : TransferCoordinate.{b,c,d}
  point : O.Regular → (ambient.m ambient.e).regular
  source : ∀ v : O.Regular → ℂ,
    (∃ f, B.S.Support (B.P x) s f ∧ ∀ δ, (B.group x).orbital (O.source δ) f = v δ) ↔
    (∃ g, ∀ δ, (ambient.m ambient.e).row (point δ) g = v δ)
  pos : (D.choice x s).pos.PrincipalChart.{u,v,w,i,g,r,o,a,b,c,d} D O.pos
  neg : (D.choice x s).neg.PrincipalChart.{u,v,w,i,g,r,o,a,b,c,d} D O.neg

namespace ReferenceChart
variable (C : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s)

def values : C.ambient.stable.Q →ₗ[ℂ] (C.O.Regular → ℂ) :=
  LinearMap.pi fun δ => C.ambient.stable.eval (C.point δ).val

def rows : SchwartzBruhat (B.group x).X →ₗ[ℂ] (C.O.Regular → ℂ) :=
  LinearMap.pi fun δ => (B.group x).orbital (C.O.source δ)

/-- Only products of projected classes on the two sides are used. -/
def products : Set C.ambient.stable.Q :=
  {q | ∃ p ∈ C.pos.A.projected, ∃ n ∈ C.neg.A.projected,
    ∀ δ, C.values q δ = C.pos.read δ p * C.neg.read δ n}

theorem common {q : C.ambient.stable.Q} (hq : q ∈ C.products)
    {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) s f)
    (e : C.rows f = C.values q) : D.OverlapTest x s f := by
  obtain ⟨_,hp,_,hn,h⟩ := hq
  obtain ⟨p,ep,rp⟩ := C.pos.lift hp
  obtain ⟨n,en,rn⟩ := C.neg.lift hn
  refine ⟨hf, ⟨p,n⟩, (C.realizes f hf _).mpr ?_, ep, en⟩
  intro δ
  unfold LocalGroup.OrderedOrbits.target OrderedCuts.pair
  rw [Distribution.tensor_apply_tensor]
  exact (congrFun e δ).trans ((h δ).trans (congrArg₂ (· * ·) (rp δ).symm (rn δ).symm))

theorem attain {q : C.ambient.stable.Q} (hq : q ∈ C.ambient.projected) :
    ∃ f, B.S.Support (B.P x) s f ∧ C.rows f = C.values q := by
  obtain ⟨g,hg⟩ := C.ambient.backward hq
  obtain ⟨f,hf,he⟩ := (C.source (C.values q)).mpr ⟨g,fun δ => (hg (C.point δ)).symm⟩
  exact ⟨f,hf,funext he⟩

theorem image {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) s f) :
    ∃ q ∈ C.ambient.projected, C.rows f = C.values q := by
  obtain ⟨g,hg⟩ := (C.source (C.rows f)).mp ⟨f,hf,fun _ => rfl⟩
  obtain ⟨q,hq,h⟩ := C.ambient.forward g
  exact ⟨q,hq,funext fun δ => ((h (C.point δ)).trans (hg δ)).symm⟩

theorem zero_mem_products : (0 : C.ambient.stable.Q) ∈ C.products := by
  exact ⟨0,C.pos.A.projected.zero_mem,0,C.neg.A.projected.zero_mem,fun δ => by simp⟩

private theorem sub_supported {f g : SchwartzBruhat (B.group x).X}
    (hf : B.S.Support (B.P x) s f)
    (hg : g ∈ Submodule.span ℂ {t : SchwartzBruhat (B.group x).X | D.OverlapTest x s t}) :
    B.S.Support (B.P x) s (f - g) := by
  have vanish (z : (B.group x).X) (h : ∀ t, D.OverlapTest x s t → t.val z = 0) :
      g z = 0 := by
    induction hg using Submodule.span_induction with
    | mem t ht => exact h t ht
    | zero => rfl
    | add t u _ _ ht hu => exact (congrArg₂ (· + ·) ht hu).trans (add_zero _)
    | smul c t _ ht => exact (congrArg (c • ·) ht).trans (smul_zero _)
  intro e
  constructor
  · intro hs z hz
    exact (congrArg₂ (· - ·) ((hf e).1 hs z hz)
      (vanish z (fun _ ht => (ht.1 e).1 hs z hz))).trans (sub_self _)
  · intro hs z hz
    exact (congrArg₂ (· - ·) ((hf e).2 hs z hz)
      (vanish z (fun _ ht => (ht.1 e).2 hs z hz))).trans (sub_self _)

def Generated : Prop := Layers.GeneratedAt (F := C.ambient.F) C.ambient.e C.products

/-- Lift the span on the simultaneous image, then use the zero product
for the remaining source orbital kernel. -/
theorem generates (h : C.Generated) {f : B.S.Test (B.P x).group}
    (hf : B.S.Support (B.P x) s f) :
    f ∈ Submodule.span ℂ {t : SchwartzBruhat (B.group x).X | D.OverlapTest x s t} := by
  let V := Submodule.span ℂ {t : SchwartzBruhat (B.group x).X | D.OverlapTest x s t}
  have le : Submodule.span ℂ (C.products ∩ (C.ambient.projected : Set _)) ≤
      (V.map C.rows).comap C.values := by
    apply Submodule.span_le.mpr
    intro q hq
    obtain ⟨g,hg,eg⟩ := C.attain hq.2
    exact ⟨g,Submodule.subset_span (C.common hq.1 hg eg),eg⟩
  obtain ⟨q,hq,eq⟩ := C.image hf
  obtain ⟨g,hg,eg⟩ := le (h hq)
  have he : C.rows (f - g) = C.values 0 := by
    rw [map_sub, eq, eg, sub_self, map_zero]
  have hk : f - g ∈ V := Submodule.subset_span
    (C.common C.zero_mem_products (sub_supported hf hg) he)
  exact (sub_add_cancel f g) ▸ V.add_mem hk hg

theorem generated_of_graded
    (h : OrderedGradedImageStatement.{u,v,w,i,g,r,o,a,b,c,d})
    (L : Layers C.ambient.F) (hl : L.TargetLeading)
    (hg : L.GradedGenerators C.ambient.e C.products) : C.Generated :=
  h.1 L C.ambient.e C.products hl hg

end ReferenceChart

theorem spansSupport_of_image
    (ho : ∀ s, ∃ C : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s, C.Generated) :
    B.S.SpansSupport (B.P x) (D.OverlapTest x) := by
  intro s f hf
  obtain ⟨C,hC⟩ := ho s
  let ev : SchwartzBruhat (B.group x).X →ₗ[ℂ] (B.S.Irr (B.P x).group → ℂ) :=
    LinearMap.pi (fun π => (B.group x).theta π)
  have h := Submodule.mem_map_of_mem (f := ev) (C.generates hC hf)
  rw [Submodule.map_span] at h
  exact h

end Transfers
end Langlands.Endoscopy.Classification.PacketTable

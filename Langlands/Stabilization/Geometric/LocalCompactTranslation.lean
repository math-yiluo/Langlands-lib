import Langlands.Stabilization.Geometric.LocalSourceRecursion

/-! # Translation of the compact weighted rows -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm
open Local Local.Weighted

universe u v w r k l z s m x

variable {Γ : Type z} {X : Type s} [TopologicalSpace X] {M : Type m} [Group M]
  [MulAction M X] {supp : Γ → Set X}
  {ι : Type w} [PartialOrder ι] [Fintype ι] {A B : ι → Tests.{u,v}}
  {W : Type k} [Group W] [TopologicalSpace W]

namespace CompactRows

variable {cI : Γ → CompactSystem.Row A ℂ}

/-- A single shift of the geometric argument, with the corresponding pullbacks
of tests and of orbital classes. Scalar character factors can be included
in the pullbacks. The diagonal case of `intertwine` relates the two maps. -/
structure Translation (h : CompactRows M supp A cI) (σ : Γ → Γ) where
  test : ∀ G, Module.End ℂ (A G).Test
  pull : ∀ G, Module.End ℂ (A G).Q
  weighted : ∀ i G f, h.J (σ i) G f = h.J i G (test G f)
  intertwine : ∀ L G f, h.system.cφ L G (test G f) = pull L (h.system.cφ L G f)

namespace Translation

variable {h : CompactRows M supp A cI} {σ : Γ → Γ} (t : h.Translation σ)

theorem ordinary (i : Γ) (G : ι) (x : (A G).Q) :
    cI (σ i) G x = cI i G (t.pull G x) := by
  have e := h.system.recursion_unique (h.J (σ i)) (cI (σ i))
    (fun H => (cI i H).comp (t.pull H)) (h.recursion (σ i)) (by
      intro H f
      have he := t.intertwine H H f
      rw [h.system.diag] at he
      simp only [LinearMap.comp_apply, ← he, h.recursion i H, t.weighted, t.intertwine])
  exact LinearMap.congr_fun (congrFun e G) x

variable (S : StableSystem.{u,v,w,r,k} A B W)

/-- The lower stable rows descend, and the pullback of a representative
of a transfer still represents the transfer of the pulled-back input. -/
structure Lower : Prop where
  descends : ∀ i G s, S.Descends (cI i) (S.child G s)
  transfer : ∀ G s x, S.proj (S.child G s)
    (t.pull (S.child G s) (S.lift (S.child G s) (S.transfer G s x))) =
      S.transfer G s (t.pull G x)

theorem principal (d : t.Lower S) (i : Γ) (G : ι) (x : (A G).Q) :
    S.stableIntegral (cI (σ i)) G x = S.stableIntegral (cI i) G (t.pull G x) := by
  unfold StableSystem.stableIntegral
  induction G using (measure S.dim).wf.induction with
  | h G ih =>
    rw [S.subtract_apply, S.subtract_apply, t.ordinary]
    congr 1
    refine Finset.sum_congr rfl fun s _ => congrArg (S.coeff G s • ·) ?_
    change S.subtract (cI (σ i)) _ (S.lift _ _) = _
    rw [ih (S.child G s) (S.smaller G s),
      ← (S.descends_iff (cI i) _).mp (d.descends i G s), d.transfer]

theorem stable (d : t.Lower S) (i : Γ) (G : ι) (hd : S.Descends (cI i) G)
    (x y : (B G).Q) (hy : S.proj G (t.pull G (S.lift G x)) = y) :
    S.stable (cI (σ i)) G x = S.stable (cI i) G y := by
  rw [← hy, (S.descends_iff (cI i) G).mp hd]
  exact t.principal S d i G (S.lift G x)

variable {C D : Tests.{u,v}} (R : EndoscopicFamily.{u,v,w,k,l} C B W)
  (I : ∀ G, Dist D →ₗ[ℂ] Dist (A G)) (δ : Γ → Dist D)
  {h' : CompactRows M supp A (fun i G => I G (δ i))} (t' : h'.Translation σ)

theorem individual (d : t'.Lower S)
    (hd : ∀ i s, S.Descends (fun G => I G (δ i)) (R.groupAt s))
    (q : Module.End ℂ C.Q)
    (tr : ∀ s x, S.proj (R.groupAt s)
      (t'.pull (R.groupAt s) (S.lift (R.groupAt s) (R.transfer s x))) =
        R.transfer s (q x)) (i : Γ) (x : C.Q) :
    R.compactIntegral S I (δ (σ i)) x = R.compactIntegral S I (δ i) (q x) := by
  rw [R.compactIntegral_apply, R.compactIntegral_apply]
  exact Finset.sum_congr rfl fun s _ => congrArg (R.coeff s * ·)
    (t'.stable S d i (R.groupAt s) (hd i s) _ _ (tr s x))

end Translation
end CompactRows

/-- The presentation of the shifted argument may be chosen independently. -/
theorem endoscopic_translate {C D : Tests.{u,v}} {κ : Type x} [Fintype κ]
    (R : κ → WeightedTransfer D W) (U : ∀ j, Submodule ℂ (Dist (R j).target))
    (I : ∀ j, Dist (R j).target →ₗ[ℂ] Dist C)
    (G : Dist D →ₗ[ℂ] Dist C) (hg : Computes R U I G)
    {γ γ' : Dist D} (d d' : ∀ j, U j)
    (hd : leviTransferSum R U d = γ) (hd' : leviTransferSum R U d' = γ')
    (q : Module.End ℂ C.Q) (hi : ∀ j x, I j (d' j) x = I j (d j) (q x)) (x : C.Q) :
    G γ' x = G γ (q x) := by
  rw [← hd', ← hd, hg, hg]
  exact Finset.sum_congr rfl fun j _ => hi j x

end Langlands.Stabilization.Geometric

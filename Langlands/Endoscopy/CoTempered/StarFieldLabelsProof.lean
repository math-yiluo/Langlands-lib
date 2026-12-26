import Langlands.Endoscopy.CoTempered.StarFieldLabels
import Langlands.Endoscopy.CoTempered.StarInducingFieldProof
import Langlands.Endoscopy.CoTempered.StarCatalogProof
import Langlands.Endoscopy.CoTempered.SwapLabelsProof
import Langlands.Endoscopy.Classification.LocalArthurPlaneProof

/-! # Reading the Weil labels after exchange -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.FiniteRepresentation
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical

universe u g r i o w t v k a l
namespace StarFieldLabels

private theorem tensor_trace {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : Extension F} {m n : ℕ+} (X : WeilArthurBlock F E m n)
    (triv : ∀ d, X.φ.val (1,d) = 1) (w : weilSubgroup F E) (a d : SL₂) :
    Matrix.trace (X.A.val ((w,a),d)).val =
      Matrix.trace (wdWeil (artinNorm F E) X.φ w).val *
      Matrix.trace (GlobalGL.arthurHom n d).val := by
  have hw (z : SL₂) : X.φ.val (w,z) = X.φ.val (w,1) := by
    calc
      _ = X.φ.val ((w,1) * (1,z)) := by simp
      _ = _ := by rw [map_mul, triv, mul_one]
  have he : X.φ.val (w,a) = wdWeil (artinNorm F E) X.φ w :=
    (hw a).trans (hw _).symm
  rw [← he]
  change (∑ j, (X.A.val ((w,a),d)).val j j) =
    (∑ j, (X.φ.val (w,a)).val j j) * ∑ l, GlobalGL.arthurEntry n d l l
  rw [← (finProdFinEquiv (m := m.val) (n := n.val)).sum_comp
    (fun j => (X.A.val ((w,a),d)).val j j), Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => X.tensor (w,a) d j j l l

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}

private theorem exchanged (s : Equiv.Perm B.C.Block) (pres : ∀ x, B.Presents x)
    (x : Key K) (ht : x.G.Tempered x.ψ) (hex : ExchangesAt B x s)
    (li : LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val)) :
    ∃ y : Key K, y.G.CoTempered y.ψ ∧ ∀ j, s ((B.P x).block j) ∈ (B.P y).blocks := by
  obtain ⟨ρ,hρ,hf⟩ := x.ψ.property
  let φ : x.G.Param := ⟨swapClass x.ψ.val, swapRep ρ, congrArg swapClass hρ,
    x.G.fits_swap ρ hf⟩
  let y : Key K := ⟨x.G,x.field_eq,φ⟩
  have hb : (B.P x).blocks.map s = (B.P y).blocks :=
    (swapLabels x φ s (swapClass_swapClass x.ψ.val) (pres x) (pres y) hex li).2.2.1
  refine ⟨y, ⟨x.ψ,ht,rfl⟩, ?_⟩
  intro j
  rw [← hb]
  exact Multiset.mem_map.mpr ⟨_, Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
    (.inr (Multiset.mem_map.mpr ⟨j, by simp, rfl⟩)))), rfl⟩

private theorem tempered {F : StarFactors.{u}} {base : V ≃ₜ* localWeilGroup F.F}
    (M : StarFieldModels (F.place base) B) (s : Equiv.Perm B.C.Block)
    (basis : W ↪ (F.place base).Label) (name : (F.place base).Label → W)
    (inv : ∀ z, basis (name z) = z) (other : W) (pres : ∀ x, B.Presents x)
    (x : Key K) (ht : x.G.Tempered x.ψ) (hex : ExchangesAt B x s)
    (li : LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val))
    (e : StarCoordinates F x.G base) :
    Nonempty (TemperedBlockLabels (M.temperedLabels s name other) basis x e) := by
  obtain ⟨y,hc,hm⟩ := exchanged s pres x ht hex li
  let b := fun j => s ((B.P x).block j)
  let X := fun j => M.block y (pres y) hc (b j) (hm j)
  refine ⟨⟨fun j => B.C.arthurPos (b j), fun j => B.C.lDim (b j),
    fun j => wdWeil (artinNorm F.F F.E) (M.first (b j)),
    fun j => (X j).simple, ?_, ?_⟩⟩
  · intro j
    change matrixConstituents (wdWeil (artinNorm F.F F.E) (X j).φ) =
      {basis (if h : (X j).weil.val.IsIrreducible then name (basisOf (X j).weil h) else other)}
    have hs : (X j).weil.val.IsIrreducible := (X j).simple
    rw [dite_eq_left hs, inv]
    exact (X j).singleton
  · intro j w d a
    have hw : e.move w = M.models.weil x.G x.field_eq w :=
      Subtype.ext ((e.agrees w).trans (M.agrees x w).symm)
    have hd : (B.C.arthurDim (b j)).toPNat' = ⟨_, B.C.arthurPos (b j)⟩ :=
      Subtype.ext (PNat.toPNat'_coe (B.C.arthurPos (b j)))
    change _ = Matrix.trace (wdWeil (artinNorm F.F F.E) (M.first (b j)) (e.move w)).val *
      Matrix.trace (GlobalGL.arthurHom (B.C.arthurDim (b j)).toPNat' d).val
    rw [← hex.trace ((B.P x).block j) w a d, M.at_key, hw, hd]
    exact tensor_trace (X j) (M.first_trivial y (pres y) hc (b j) (hm j)) _ a d

end StarFieldLabels

open StarFieldLabels in
theorem starFieldLabels : StarFieldLabelsStatement.{u,g,r,i,o,w,t,v,k,a,l} := by
  intro V _ _ K B J Λ S R W ok c M s A pres hex h
  let e := Equiv.ofBijective c.blocks.basis ⟨c.blocks.basis.injective,h⟩
  obtain ⟨cat,li⟩ := starCatalog A M.models M.compatible
  refine ⟨cat,li,?_,?_⟩
  · intro x
    exact ⟨⟨⟨M.move x,M.agrees x⟩⟩, fun ht => tempered M s c.blocks.basis e.symm
      e.apply_symm_apply c.X.block pres x ht (hex x) (li x)⟩
  · let ρ := fun b => (⟨_,c.mark.ordinary.continuous b⟩ : ContinuousObjects.{u,0} _)
    let f := fun b => e.symm (basisOf (ρ b) (c.mark.ordinary.simple b))
    have hf (b) : matrixConstituents (c.mark.ordinary.weil b) = {c.blocks.basis (f b)} := by
      change _ = {e (e.symm _)}
      rw [e.apply_symm_apply, matrixConstituents, dite_eq_left (c.mark.ordinary.continuous b)]
      exact weilConstituents_irreducible (ρ b) (c.mark.ordinary.simple b)
    refine ⟨⟨f,fun z _ => hf z.ρ,hf _⟩,?_,hf⟩
    apply c.blocks.basis.injective
    exact Multiset.singleton_inj.mp ((hf c.mark.ρ).symm.trans
      (c.mark.ordinary.marked.trans c.blocks.gl))

end Langlands.Endoscopy.CoTempered

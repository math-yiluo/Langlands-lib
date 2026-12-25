import Langlands.Endoscopy.Generic.TensorFiber
import Langlands.Endoscopy.Generic.QuotientOrbitsProof
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof

/-! # Invariance on the product of two finite cones -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory ClassicalPacket MulAction Filter
open HarmonicAnalysis.Distribution HarmonicAnalysis.Distribution.TensorProductProof

universe g i j v w o p k l

/-- Invariance of two distributions implies invariance of their tensor product. -/
private theorem tensorInvariant {Y Z : Type} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] [TopologicalSpace Z]
    [T2Space Z] [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z]
    (a : Y ≃ₜ Y) (b : Z ≃ₜ Z) (D : Distribution Y) (E : Distribution Z)
    (ha : pushforward a D = D) (hb : pushforward b E = E) :
    pushforward (a.prodCongr b) (Distribution.tensor D E) = Distribution.tensor D E := by
  apply LinearMap.ext
  intro f
  obtain ⟨n, u, v, rfl⟩ := exists_eq_sum_tensor f
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : Hecke.TestFunction.pullback (a.prodCongr b) (SchwartzBruhat.tensor (u j) (v j)) =
      SchwartzBruhat.tensor (Hecke.TestFunction.pullback a (u j))
        (Hecke.TestFunction.pullback b (v j)) := by ext x; rfl
  rw [pushforward_apply, he, tensor_apply_tensor, tensor_apply_tensor,
    ← pushforward_apply, ← pushforward_apply b E, ha, hb]

set_option maxHeartbeats 600000 in
/-- The finite set of representatives and the invariant distributions both multiply. -/
theorem tensorFiber : TensorFiberStatement.{g,i,j,v,w,o,p,k,l} := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ _ μ _ H _ _ _ _ _ _ _ _ _ ν _
    I J π σ adm irr O P _ _ A B T _ _ _ _ m n f h hf hh
  let := t2Space_of_finiteDimensional F A.Y
  let := t2Space_of_finiteDimensional F B.Y
  let := locallyCompactSpace_of_finiteDimensional F A.Y
  let := locallyCompactSpace_of_finiteDimensional F B.Y
  have := A.totallyDisconnectedSpace
  have := B.totallyDisconnectedSpace
  let C := T.model
  let hc : ContinuousSMul (G × H) C.Y := ⟨by
    change Continuous fun p : (G × H) × (A.Y × B.Y) => (p.1.1 • p.2.1, p.1.2 • p.2.2)
    exact (continuous_fst.fst.smul continuous_snd.fst).prodMk
      (continuous_fst.snd.smul continuous_snd.snd)⟩
  let hs : SMulCommClass (G × H) F C.Y := ⟨fun g t x =>
    Prod.ext (smul_comm g.1 t x.1) (smul_comm g.2 t x.2)⟩
  refine ⟨hc, hs, ?_, ?_⟩
  · obtain ⟨cf, if', ⟨zf, s, D, ef, df⟩, -⟩ := hf
    obtain ⟨ch, ih, ⟨zh, t, E, eh, de⟩, -⟩ := hh
    refine ⟨(Fin.continuous_append m n).comp
      ((cf.comp continuous_fst).prodMk (ch.comp continuous_snd)), ?_, ?_, C.reg, C.lower⟩
    · intro g x
      change Fin.append (f (g.1 • x.1)) (h (g.2 • x.2)) = Fin.append (f x.1) (h x.2)
      rw [if', ih]
    let : MulAction (G × H) (A.Y × B.Y) := C.act
    let : ContinuousSMul (G × H) (A.Y × B.Y) := hc
    change (tensorGermData A.D B.D).FiniteCone (G × H)
      ((fun x : A.Y × B.Y => Fin.append (f x.1) (h x.2)) ⁻¹' {Fin.append (f 0) (h 0)})
    have orbits (x : A.Y × B.Y) : orbit (G × H) x =
        orbit G x.1 ×ˢ orbit H x.2 := by
      ext y
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨⟨g.1, rfl⟩, ⟨g.2, rfl⟩⟩
      · rintro ⟨⟨g,hg⟩,⟨k,hk⟩⟩
        exact ⟨(g,k), Prod.ext hg hk⟩
    have cone : (fun x : A.Y × B.Y => Fin.append (f x.1) (h x.2)) ⁻¹'
        {Fin.append (f 0) (h 0)} = (f ⁻¹' {f 0}) ×ˢ (h ⁻¹' {h 0}) := by
      ext x
      change Fin.appendEquiv m n (f x.1, h x.2) = Fin.appendEquiv m n (f 0, h 0) ↔
        f x.1 = f 0 ∧ h x.2 = h 0
      rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    refine ⟨cone.symm ▸ zf.prod zh, s ×ˢ t, fun x => Distribution.tensor (D x.1) (E x.2), ?_, ?_⟩
    · rw [cone, ef, eh]
      ext y
      simp only [Set.mem_prod, Set.mem_iUnion, exists_prop, orbits, Finset.mem_product]
      constructor
      · rintro ⟨⟨x,hx,hg⟩,⟨z,hz,hk⟩⟩
        exact ⟨(x,z), ⟨hx,hz⟩, hg,hk⟩
      · rintro ⟨x, ⟨hx,hz⟩, hg,hk⟩
        exact ⟨⟨x.1,hx,hg⟩, ⟨x.2,hz,hk⟩⟩
    · intro x hx
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hx
      obtain ⟨dx, sx, ox, ix⟩ := df x.1 hx
      obtain ⟨ey, sy, oy, iy⟩ := de x.2 hy
      refine ⟨?_, ?_, ?_, fun g => tensorInvariant _ _ _ _ (ix g.1) (iy g.2)⟩
      · rcases dx with ⟨a, ea⟩ | ⟨a, ea⟩ <;> rcases ey with ⟨b, eb⟩ | ⟨b, eb⟩
        · exact Or.inl ⟨(a,b), congrArg₂ Distribution.tensor ea eb⟩
        · exact Or.inr ⟨.inr (.inl (a,b)), congrArg₂ Distribution.tensor ea eb⟩
        · exact Or.inr ⟨.inl (a,b), congrArg₂ Distribution.tensor ea eb⟩
        · exact Or.inr ⟨.inr (.inr (a,b)), congrArg₂ Distribution.tensor ea eb⟩
      · apply (support_subset_iff_mem_supportedOn isClosed_closure _).mp
        rw [supportTensor, orbits, closure_prod_eq]
        exact Set.prod_mono ((support_subset_iff_mem_supportedOn isClosed_closure _).mpr sx)
          ((support_subset_iff_mem_supportedOn isClosed_closure _).mpr sy)
      · rw [supportTensor, orbits]
        exact Set.prod_mono ox oy
  · rintro c d ⟨e, he, ie, je⟩ ⟨u, hu, iu, ju⟩
    refine ⟨e.prodCongr u, ?_, ?_, ?_⟩
    · filter_upwards [(continuous_fst.tendsto (1 : G × H)).eventually he,
        (continuous_snd.tendsto (1 : G × H)).eventually hu] with x hx hy
      exact Prod.ext hx hy
    · intro x y
      change HarmonicAnalysis.UnitConjugation.prodBilinForm A.β B.β
        (e x.1, u x.2) (e y.1, u y.2) = HarmonicAnalysis.UnitConjugation.prodBilinForm A.β B.β (x.1, x.2) (y.1, y.2)
      simp only [HarmonicAnalysis.UnitConjugation.prodBilinForm_apply, ie, iu]
    · intro r φ
      have ha : pushforward e.symm.toHomeomorph (A.D.regular r.1) = A.D.regular r.1 :=
        LinearMap.ext (je r.1)
      have hb : pushforward u.symm.toHomeomorph (B.D.regular r.2) = B.D.regular r.2 :=
        LinearMap.ext (ju r.2)
      exact DFunLike.congr_fun (tensorInvariant _ _ _ _ ha hb) φ

end Langlands.Endoscopy.Generic

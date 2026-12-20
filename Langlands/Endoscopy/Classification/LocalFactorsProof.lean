import Langlands.Endoscopy.Classification.LocalFactors
import Langlands.Endoscopy.Classification.DeligneDetection
import Langlands.Endoscopy.Generic.DescentProof

/-! # The Deligne restriction of a classical parameter and its two factors -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Packet DeligneDetection

universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W]

/-- The swap preserves the prescribed form and determinant in all four families. -/
theorem Index.fits_swap (G : Index (Quadratic W)) (ρ : ARep nonarchimedean G.Weil G.degree)
    (h : G.Fits ρ.val) : G.Fits (swapRep ρ).val := by
  cases G with
  | oddSO n | sp n =>
    obtain ⟨⟨hs, B, ⟨hB, hi⟩, ht⟩, hd⟩ := h
    refine ⟨⟨hs, B, ⟨hB, ?_⟩, ht⟩, ?_⟩
    · rintro ⟨⟨w,d⟩,a⟩ x y
      exact hi ((w,a),d) x y
    · apply MonoidHom.ext
      rintro ⟨⟨w,d⟩,a⟩
      exact DFunLike.congr_fun hd ((w,a),d)
  | evenO n η _ =>
    obtain ⟨⟨hs, B, ⟨hB, hi⟩, ht⟩, hd⟩ := h
    refine ⟨⟨hs, B, ⟨hB, ?_⟩, ht⟩, ?_⟩
    · rintro ⟨⟨w,d⟩,a⟩ x y
      exact hi ((w,a),d) x y
    · apply MonoidHom.ext
      rintro ⟨⟨w,d⟩,a⟩
      cases η <;> exact DFunLike.congr_fun hd ((w,a),d)
  | unitary E n =>
    obtain ⟨hs, B, ⟨hB, hi⟩, ht⟩ := h
    refine ⟨hs, B, ⟨hB, ?_⟩, ht⟩
    rintro ⟨⟨w,d⟩,a⟩ x y
    exact hi ((w,a),d) x y

/-- Test co-temperedness on any representative of the conjugacy class. -/
theorem Index.coTempered_iff_deligne (G : Index (Quadratic W)) (ψ : G.Param)
    (ρ : ARep nonarchimedean G.Weil G.degree) (he : aClassOf ρ = ψ.val) :
    G.CoTempered ψ ↔ ∀ d : SL₂, ρ.val ((1,d),1) = 1 := by
  constructor
  · rintro ⟨φ, ⟨σ, hσ, ht⟩, hφ⟩ d
    have hh : aClassOf (swapRep σ) = aClassOf ρ :=
      (congrArg swapClass hσ).trans (hφ.trans he.symm)
    obtain ⟨g, hg⟩ := Quotient.exact hh
    have eq : g * σ.val (1,d) = ρ.val ((1,d),1) * g := hg ((1,d),1)
    rw [ht, mul_one] at eq
    exact mul_right_cancel (eq.symm.trans (one_mul g).symm)
  · intro ht
    obtain ⟨σ, hσ, hs⟩ := ψ.property
    refine ⟨⟨aClassOf (swapRep ρ), swapRep σ, congrArg swapClass (hσ.trans he.symm),
      G.fits_swap σ hs⟩, ⟨swapRep ρ, rfl, ht⟩, he⟩

namespace PacketTable
variable {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- The scalar of `WeilTwists` is one at the identity of the Weil group, and the trace is
invariant under the change of basis. -/
lemma deligneTwist_of_weilTwists (hw : B.WeilTwists) : B.DeligneTwist := by
  intro G H p q η hη hsd b d
  obtain ⟨e, χ, A, he⟩ := hw G H p q η hη hsd b
  have h := he 1 d 1
  rw [map_one, map_one, Units.val_one, one_smul] at h
  rw [← Matrix.trace_toLin'_eq, ← Matrix.trace_toLin'_eq, h, LinearMap.trace_conj']

/-- Restriction of a representation of the Arthur source to the Deligne factor `SL₂`. -/
private def restriction {n : ℕ} (ρ : ARep nonarchimedean W n) : SL₂ →* ComplexGL n :=
  ρ.val.comp ((MonoidHom.inl (W × SL₂) SL₂).comp (MonoidHom.inr W SL₂))

/-- On a presented key, co-temperedness is triviality of the Deligne action on every block. -/
theorem coTempered_iff_blocks (x : Key K) (hp : B.Presents x) :
    x.G.CoTempered x.ψ ↔ B.TrivialDeligneBlocks x := by
  obtain ⟨ρ, he, htr⟩ := hp.1
  rw [x.G.coTempered_iff_deligne x.ψ ρ he]
  exact trivial_iff (restriction ρ) (dim := B.C.dim)
    (fun b => restriction (B.block x.G x.field_eq b)) (B.P x).blocks
    (fun d => htr ((1,d),1))

/-- Let a side at `x` twist a submultiset of the blocks of `x`. If the Deligne action is trivial
on every block of `x` and the restricted traces are preserved by twists, then the side's key,
when presented, is co-tempered. -/
lemma Side.coTempered_of_le {x : Key K} {M : Multiset B.C.Block} (d : B.Side x M)
    (hM : M ≤ (B.P x).blocks) (hp : B.Presents d.key) (ht : B.DeligneTwist)
    (hc : B.TrivialDeligneBlocks x) : d.key.G.CoTempered d.key.ψ := by
  apply (B.coTempered_iff_blocks _ hp).mpr
  intro b hb
  rw [d.eq, d.factor.twisted] at hb
  obtain ⟨c, hmem, rfl⟩ := Multiset.mem_map.mp hb
  let ρ := restriction (B.block x.G x.field_eq c)
  let σ := restriction (B.block d.key.G d.key.field_eq (B.C.twist d.factor.eta c))
  have eq : ∀ g, Matrix.trace (σ g).val = Matrix.trace (ρ g).val :=
    ht _ _ _ _ _ d.factor.isCharacter d.factor.selfDual c
  have he : defect σ = defect ρ := by
    apply Nat.cast_injective (R := ℂ)
    rw [defect_trace, defect_trace]
    simp only [eq]
  exact (defect_zero σ).mp (he.trans ((defect_zero ρ).mpr (hc c (Multiset.mem_of_le hM hmem))))

end PacketTable

/-- Degree additivity, strict descent at nonzero classes and co-temperedness of both chosen
twisted factors. -/
theorem localFactors : LocalFactorsStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B
  refine ⟨B.deligneTwist_of_weilTwists, B.coTempered_iff_blocks, ?_⟩
  intro D x s
  let d := D.choice x s
  have ht : Generic.TwistDimensions B.C := fun η h _ b =>
    ⟨B.twist_dim η h b, B.twist_arthur η h b⟩
  have hsplit := Generic.split_blocks (P := B.P x) s
  refine ⟨?_, ?_, ?_⟩
  · rw [← B.degree d.pos.key, ← B.degree d.neg.key, ← B.degree x,
      d.pos.eq, d.neg.eq, Generic.factor_dimension ht, Generic.factor_dimension ht, ← hsplit]
    simp only [ECR.Catalog.dimension, Multiset.map_add, Multiset.sum_add]
  · intro hne
    have h := Generic.splitDescent ht (B.P x) s hne ⟨d.pos.factor, d.neg.factor⟩
    rw [← B.degree d.pos.key, ← B.degree d.neg.key, ← B.degree x, d.pos.eq, d.neg.eq]
    exact ⟨h.2.1, h.2.2.1⟩
  · intro hp he hc
    have hb := (B.coTempered_iff_blocks _ (hp x)).mp hc
    exact ⟨PacketTable.Side.coTempered_of_le B d.pos (by rw [← hsplit]; exact le_self_add)
             (hp _) he hb,
           PacketTable.Side.coTempered_of_le B d.neg (by rw [← hsplit]; exact le_add_self)
             (hp _) he hb⟩

end Langlands.Endoscopy.Classification

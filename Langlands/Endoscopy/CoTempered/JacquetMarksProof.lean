import Langlands.Endoscopy.CoTempered.JacquetMarks

/-! # Marking comparison from ordered negative induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MixedEndpoint JacquetWord MixedTail
open scoped Classical
universe u g r i o w t v k a l h f q j

/-- The negative Jacquet word has a nonzero coefficient at the specified tail. -/
private theorem embeddingCoefficient {U : Type j} {N : ℕ → Module.End ℕ (U →₀ ℕ)} {a b : U}
    {d k s : ℕ} (word : JacquetWordStatement.{f,q,j}) (hd : 2 ≤ d)
    (Z : JacquetEmbedding.{f,q,j} N a b d k s) : applyWord N d k s (atom a) b ≠ 0 := by
  let := Z.prime
  let := Z.ng
  have h := (word Z.F Z.P Z.ρ Z.x Z.G Z.line Z.bound N d k s Z.z Z.D Z.π Z.start Z.last
    hd Z.offset Z.fits Z.finite Z.reads Z.sub).1
  rw [Z.source, Z.target] at h
  exact h

/-- The initial power acts first in both forms of the operator. -/
private theorem applyWord_eq_string {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {T : JacquetTable B W} {ρ : W} (L : JacquetRun T ρ) (d m s : ℕ) :
    applyWord L.N d m s = L.string d m s := by
  unfold applyWord
  induction s with
  | zero => rw [rise, one_mul, JacquetRun.string]
  | succ s ih => rw [rise, mul_assoc, ih, JacquetRun.string]

/-- The original two summands give markings for both orders of extraction. -/
theorem jacquetMarks : JacquetMarksStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,q} := by
  intro word V _ _ K B J Λ S R W _ ok c b C T D E L A A' H H' I I' tr
  have diff : (∀ e, (c.X.block, e) ∉ c.X.φ₀) → c.X.block ≠ C.ρ := by
    intro empty he
    apply empty C.d
    rw [he]
    exact C.mem C.d le_rfl C.dt rfl
  refine ⟨A.mark H I, A'.mark H' I', ?_, ?_⟩
  · intro ha emb odd empty
    obtain ⟨Z⟩ := emb odd empty
    have hn := embeddingCoefficient word C.hd Z
    rw [applyWord_eq_string] at hn
    exact (tr.1 ha).2 A A' H (diff empty) hn
  · intro hb prev emb odd empty
    obtain ⟨Z⟩ := emb odd empty
    have hn := embeddingCoefficient word C.hd Z
    rw [applyWord, rise, one_mul] at hn
    exact (tr.2 hb prev).2 A A' H (diff empty) hn

end Langlands.Endoscopy.CoTempered

import Langlands.Endoscopy.Weighted.DiagramPairSlice

/-! # Pinning-vector transport from chamber normalizers -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Nonstandard DiagramRootSymmetry Principal
open scoped Classical

variable {Λ Γ : Type} [Group Λ] [Group Γ] {J M N V : Type*} [Group J]
  [MulDistribMulAction Λ J] [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N}
  {j : M →* J}

namespace Adjacent.PinnedVector
variable {P : Type*} [CommGroup P] {R : Adjacent M P}
  [MulAction J V] [MulAction Λ V] (v : R.PinnedVector j V)
  {b : Λ} {n m g : J} {ρ : MulAut (P × P)}
  (hm : ∀ k : J, ∀ y : V, b • (k • y) = (b • k) • (b • y))
  (hn : ∀ u, j (Z.act₀ b u) = n * b • j u * n⁻¹)
  (hp : ∀ t, n • b • v.family t = v.family (ρ t))

include hm hn hp in
/-- Transport of all simple pinning vectors determines the action on
root values, including the permutation of the two columns. -/
theorem root_transport (u : M) : R.roots (Z.act₀ b u) = ρ (R.roots u) := by
  have h₁ : n • b • v.family 1 = v.family 1 := by rw [hp,map_one]
  apply v.inj
  calc
    _ = j (Z.act₀ b u) • v.family 1 := (v.weights _).symm
    _ = (n * b • j u * n⁻¹) • (n • b • v.family 1) := by rw [h₁,hn]
    _ = n • b • (j u • v.family 1) := by rw [mul_smul,inv_smul_smul,mul_smul,hm]
    _ = _ := by rw [v.weights,hp]; rfl

/-- The second word preserves the transported inner vector before
conjugation by the discrepancy element. -/
def transport {c : P × P} {d : P} (hd : ρ (d,d) = (d,d))
    (hw : ∀ u, j u • v.family c = v.family (R.roots u * c))
    (y : V) (hy : g • y = v.family c) (hi : m • b • y = y) :
    Transport v Z b g n m c d where
  ρ := ρ
  roots := v.root_transport hm hn hp
  constant := hd
  weights := hw
  source := b • v.family c
  first := hp _
  second := by rw [← hy,hm,mul_smul,inv_smul_smul,mul_smul,hi]

end Adjacent.PinnedVector

namespace SignedAction.Words.Sections
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G} {a : DiagramRootSymmetry C Λ}
  {n m : Λ → J} {K : Type} [Field K] {δ : Λ →* MulAut Kˣ}
  {r : a.orientation.signs.Coordinates δ Z} {L : SignedAction Γ a.orientation.signs}
  {g : J} {v : N} {A₀ B₀ : a.Pos → Kˣ} {x : L.Words r j n m g v A₀ B₀}
  {I I' : Type} [Fintype I] [Fintype I'] (s : x.Sections I I')
  {h : Λ} {i : a.Pos} (w : a.AdjacentChamber h i)

/-- The change of chamber multiplies the outer normalizer by a torus
element, so its action on the embedded torus is unchanged. -/
theorem first_action (b : Λ) (u : M) :
    j (Z.act₀ b u) = (s.words w).first b * b • j u * ((s.words w).first b)⁻¹ := by
  have he : ∃ t, (s.words w).first b = j t * n b :=
    ⟨_,s.p.restriction.inChamber_eq w.signs s.p.labels (s.p.chamber w) b⟩
  obtain ⟨t,ht⟩ := he
  rw [ht,mul_inv_rev,← mul_assoc, mul_assoc (j t * n b),mul_assoc (j t),← mul_assoc (n b),← x.act]
  rw [← map_mul,mul_comm,map_mul,mul_inv_cancel_right]

variable {P₀ : Type*} [CommGroup P₀] {R : Adjacent M P₀} [MulAction J V] [MulAction Λ V]
  (z : R.PinnedVector j V)

def transport {b : Λ} {c : P₀ × P₀} {d : P₀}
    (hm : ∀ k : J, ∀ y : V, b • (k • y) = (b • k) • (b • y)) (ρ : MulAut (P₀ × P₀))
    (hp : ∀ t, (s.words w).first b • b • z.family t = z.family (ρ t))
    (hd : ρ (d,d) = (d,d)) (hw : ∀ u, j u • z.family c = z.family (R.roots u * c))
    (y : V) (hy : g • y = z.family c) (hi : (s.words w).second b • b • y = y) :
    Adjacent.Transport z Z b g ((s.words w).first b) ((s.words w).second b) c d :=
  z.transport hm (s.first_action w b) hp hd hw y hy hi

end SignedAction.Words.Sections
end Langlands.Endoscopy.Weighted.WeylCup

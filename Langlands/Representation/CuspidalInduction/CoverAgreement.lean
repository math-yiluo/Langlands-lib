import Langlands.Representation.CuspidalInduction.CoverSection

/-! Propagate agreement using common middle elements, small elements
and conjugation. The agreement subgroup lies downstairs. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G} {K : T → Subgroup G} {j k : SectionAt q K}

def agreement (j k : SectionAt q K) (x : T) : Subgroup G :=
  ((j.lift x).eqLocus (k.lift x)).map (K x).subtype

theorem mem_agreement {x : T} (a : K x) :
    a.val ∈ agreement j k x ↔ j.lift x a = k.lift x a := by
  constructor
  · rintro ⟨b,hb,eq⟩
    have e : b = a := Subtype.ext eq
    exact e ▸ (show j.lift x b = k.lift x b from hb)
  exact fun h => ⟨a,h,rfl⟩

theorem Common.contains {x y : T} (c : Common j k x y) (z : T)
    {g : G} (hx : g ∈ K x) (hy : g ∈ K y) (hz : g ∈ K z) :
    g ∈ agreement j k z := by
  apply (mem_agreement (j := j) (k := k) (x := z) ⟨g,hz⟩).mpr
  rw [j.overlap (x := x) (y := z) ⟨g,hx⟩ ⟨g,hz⟩ rfl,
    k.overlap (x := y) (y := z) ⟨g,hy⟩ ⟨g,hz⟩ rfl]
  exact c _ _ rfl

theorem Common.move [MulAction G T] (onto : Function.Surjective q)
    (conj : ∀ g : G, ∀ x, MovesGroup g (K x) (K (g • x)))
    {x y : T} (c : Common j k x y) (g : G) : Common j k (g • x) (g • y) := by
  obtain ⟨e,rfl⟩ := onto g
  intro a b eq
  let d := (q e)⁻¹ * a.val * q e
  have h : q e * d * (q e)⁻¹ = a.val := by simp [d,mul_assoc]
  let u : K x := ⟨d,(conj (q e) x d).mpr (by rw [h];exact a.property)⟩
  let v : K y := ⟨d,(conj (q e) y d).mpr (by rw [h,eq];exact b.property)⟩
  rw [j.equiv e x _ u a h.symm,k.equiv e y _ v b (h.trans eq).symm,c u v rfl]

theorem SectionAt.ext (h : ∀ x, K x ≤ agreement j k x) : j = k := by
  have e : j.lift = k.lift := by
    funext x
    exact MonoidHom.ext fun a => (mem_agreement a).mp (h x a.property)
  cases j
  cases k
  congr

end CuspidalInduction.Cover

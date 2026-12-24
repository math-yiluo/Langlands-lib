import Langlands.Stabilization.Geometric.Descent.PairOrbit

/-! # Uniqueness of the geometric block of an ordinary semisimple class -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace MultipleGroup.GeometricallyConjugate

variable {F : Type u} [Field F] [CharZero F] {M : MultipleGroup F}
    {i j k : M.Index} {x : (M.component i).points} {y : (M.component j).points}
    {z : (M.component k).points}

private theorem map_conj {A B : Type*} [Group A] [Group B] (f : A ≃* B) {a b : A}
    (h : IsConj a b) : IsConj (f a) (f b) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨f g, by rw [← hg, map_mul, map_mul, map_inv]⟩

private theorem self_apply {f : Frame M.component} (b : barSpec F ⟶ (M.component i).G.X) :
    (f.ψ i i).toFun (𝟙 _) b = b := by
  apply ((f.ψ i i).toFun (𝟙 _)).injective
  exact (f.comp i i i (𝟙 _) b).symm

theorem refl (x : (M.component i).points) : M.GeometricallyConjugate x x := by
  intro f _
  rw [self_apply]

theorem symm (h : M.GeometricallyConjugate x y) : M.GeometricallyConjugate y x := by
  unfold MultipleGroup.GeometricallyConjugate
  intro a f hf
  have hh := (map_conj ((f.ψ j i).toFun (𝟙 _)) (h f hf)).symm
  rw [← f.comp, self_apply] at hh
  exact hh

theorem trans (h : M.GeometricallyConjugate x y) (h' : M.GeometricallyConjugate y z) :
    M.GeometricallyConjugate x z := by
  unfold MultipleGroup.GeometricallyConjugate
  intro a f hf
  rw [f.comp i j k]
  exact (h f hf).trans (map_conj ((f.ψ i j).toFun (𝟙 _)) (h' f hf))

theorem central_conj (h : M.GeometricallyConjugate x y) (Z : CentralTorus M)
    (t : rationalPoints Z.Z.toGrp) (g : (M.component j).points) :
    M.GeometricallyConjugate (i := i) (j := j) (rationalPoints.map (Z.embed i) t * x)
      (rationalPoints.map (Z.embed j) t * MulAut.conj g y) := by
  unfold MultipleGroup.GeometricallyConjugate
  intro a f hf
  let e := (f.ψ i j).toFun (𝟙 (barSpec F))
  have ht : e (a ≫ rationalPoints.map (Z.embed j) t) = a ≫ rationalPoints.map (Z.embed i) t := by
    simp only [rationalPoints.map_apply, ← Category.assoc]
    exact Z.compatible f hf i j _ _
  have hz : a ≫ rationalPoints.map (Z.embed i) t ∈
      (GroupScheme.center (M.component i).G).carrier (barSpec F) := by
    rw [rationalPoints.map_apply, ← Category.assoc]
    exact Z.central i _ _
  have hg : IsConj (a ≫ y) (a ≫ MulAut.conj g y) := by
    exact isConj_iff.mpr ⟨a ≫ g, by rw [MulAut.conj_apply, MonObj.comp_mul,
      MonObj.comp_mul, GrpObj.comp_inv]⟩
  obtain ⟨b, hb⟩ := isConj_iff.mp ((h f hf).trans (map_conj e hg))
  rw [MonObj.comp_mul, MonObj.comp_mul, map_mul, ht]
  apply isConj_iff.mpr
  exact ⟨b, by rw [← mul_assoc, ← (commute_of_mem_center hz b).eq, mul_assoc, mul_assoc, ← mul_assoc b, hb]⟩

end MultipleGroup.GeometricallyConjugate

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}

namespace GlobalCentralTorus.Character

variable {c d e : ζ.SS S}

theorem stablePart_symm (h : d ∈ ζ.stablePart S c) : c ∈ ζ.stablePart S d := by
  obtain ⟨x, y, hx, hy, h⟩ := h
  exact ⟨y, x, hy, hx, fun v => (h v).symm⟩

theorem stablePart_trans (h : d ∈ ζ.stablePart S c) (h' : e ∈ ζ.stablePart S d) :
    e ∈ ζ.stablePart S c := by
  obtain ⟨x, y, hx, hy, h⟩ := h
  obtain ⟨y', z, hy', hz, h'⟩ := h'
  obtain ⟨j, a, ha, _⟩ := d.property
  rw [ha] at hy hy'
  obtain ⟨t, g, rfl⟩ := hy
  obtain ⟨t', g', rfl⟩ := hy'
  let u := t' * t⁻¹
  let k := g' * g⁻¹
  have he : Z.embedAt S j u * MulAut.conj k.val
      (Z.embedAt S j t * MulAut.conj g.val a.val) = Z.embedAt S j t' * MulAut.conj g'.val a.val := by
    rw [map_mul (MulAut.conj k.val), Z.conj_embedAt, ← mul_assoc, ← map_mul, ← MulAut.mul_apply, ← map_mul]
    simp [u, k]
  refine ⟨⟨x.1, Z.embedAt S x.1 u * x.2⟩, z, ?_, hz, ?_⟩
  · obtain ⟨i, b, hb, _⟩ := c.property
    rw [hb] at hx ⊢
    obtain ⟨s, l, rfl⟩ := hx
    exact ⟨u * s, l, by rw [map_mul (Z.embedAt S i) u s, mul_assoc]⟩
  · rw [← he] at h'
    exact fun v => ((h v).central_conj (Z.localTorus v.val) (u v) (k.val v)).trans (h' v)

theorem part_eq_of_mem {p p' : ζ.Part S} (h : c ∈ p.val) (h' : c ∈ p'.val) : p = p' := by
  obtain ⟨a, ha⟩ := p.property
  obtain ⟨b, hb⟩ := p'.property
  apply Subtype.ext
  rw [← ha] at h ⊢
  rw [← hb] at h' ⊢
  exact Set.Subset.antisymm (fun _ hx => stablePart_trans (stablePart_trans h' (stablePart_symm h)) hx)
    (fun _ hx => stablePart_trans (stablePart_trans h (stablePart_symm h')) hx)

/-- The geometric block determined by an ordinary semisimple support class. -/
def blockOf (c : ζ.SS S) : ζ.Part S := ⟨ζ.stablePart S c, c, rfl⟩

theorem blockOf_eq {p : ζ.Part S} (h : c ∈ p.val) : blockOf c = p := by
  obtain ⟨j, x, hx, _⟩ := c.property
  have hm : (⟨j, x.val⟩ : G.Points S) ∈ c.val := hx.symm ▸ Z.mem_orbit _ _ _
  exact part_eq_of_mem ⟨_, _, hm, hm, fun _ => MultipleGroup.GeometricallyConjugate.refl _⟩ h

end GlobalCentralTorus.Character

variable {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}

namespace Descent.InvariantTerm

theorem pairOrbit_block (X : InvariantTerm.{u,v,w,r} A e) (p : RationalPair G X.i X.s)
    {K : Levels (G.component X.i).G} (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S K) (hs : BoundedOutside S X.s) (hp : p.Meets S K) :
    (A.orbital (X.pairOrbit p hS hK hs hp).orbitalClass).1 = e.1 := by
  have h := GlobalCentralTorus.Character.blockOf_eq
    (A.liesOver (A.orbital (X.pairOrbit p hS hK hs hp).orbitalClass))
  rw [X.pairOrbit_semisimple, GlobalCentralTorus.Character.blockOf_eq (A.liesOver e)] at h
  exact h.symm

end Descent.InvariantTerm
end Langlands.Stabilization.Geometric

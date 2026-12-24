import Langlands.Endoscopy.Weighted.DiagramRootSymmetry

/-! # Maps from the diagram coordinates to a common root system -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

variable (n : R.Index → ℤ) (r : NormRoots X R)

/-- The copy flag reverses evaluations on the opposite root. -/
def onCopy {L : Type*} [CommGroup L] (k : R.Place Ω) (v : L) := if q.copy b k then v⁻¹ else v

private theorem onCopy_inside {L : Type*} [CommGroup L] (k : q.Inside (q.gauges b)) (v : L) :
    q.onCopy b (q.allPlace b (.inl k)) v = v := by
  change q.onCopy b ⟨k.1.val,k.2.val⟩ v = _
  simp [onCopy,copy,q.symm_of_support k.1]

theorem geom_coroot_apply (i : q.AllPositive b) (t : Ωˣ) :
    (q.allGeom b n r).coroot i t = q.onCopy b (q.allPlace b i)
      (q.rawCoroot b (q.allPlace b i) t ^ n (q.allPlace b i).1) := by
  cases i with
  | inl k =>
    rw [q.onCopy_inside]
    change ((q.rowCoroot b k.1).eval k.2.val ^ n k.1.val) t =
      q.rawCoroot b ⟨k.1.val,k.2.val⟩ t ^ n k.1.val
    simp only [MonoidHom.zpow_apply,rawCoroot,dite_eq_left (q.symm_of_support k.1)]
  | inr k =>
    change (Outside.extend (q.rawCoroot b) k.val ^ n k.val.1.val) t =
      q.onCopy b (Outside.place k.val) (q.rawCoroot b (Outside.place k.val) t ^ n k.val.1.val)
    rw [onCopy,q.positive_copy,Outside.extend]
    split <;> simp

theorem geom_root_apply (i : q.AllPositive b) (v : V) :
    (q.allGeom b n r).root i v = q.onCopy b (q.allPlace b i) (r.eval (q.allPlace b i) v) := by
  cases i with
  | inl k => rw [q.onCopy_inside]; rfl
  | inr k =>
    change Outside.extend r.eval k.val v = q.onCopy b (Outside.place k.val) _
    rw [onCopy,q.positive_copy,Outside.extend]
    split <;> rfl

variable [TopologicalSpace U'] (u : q.DualNormRoots p Y z)

theorem dual_coroot_apply (i : q.AllPositive b) (t : ℂˣ) :
    (q.allDual b n u).coroot i t = q.onCopy b (q.allPlace b i) ((u.eval (q.allPlace b i) t)⁻¹) := by
  cases i with
  | inl k => rw [q.onCopy_inside]; rfl
  | inr k =>
    change (Outside.extend (fun j => (u.eval j).toMonoidHom) k.val)⁻¹ t =
      q.onCopy b (Outside.place k.val) _
    rw [onCopy,q.positive_copy,Outside.extend]
    split <;> rfl

theorem dual_root_apply (i : q.AllPositive b) (v : V') :
    (q.allDual b n u).root i v = q.onCopy b (q.allPlace b i)
      ((q.rawDual b u (q.allPlace b i) v ^ n (q.allPlace b i).1)⁻¹) := by
  cases i with
  | inl k =>
    rw [q.onCopy_inside]
    change ((q.rowDual b k.1).eval k.2.val ^ n k.1.val)⁻¹ v =
      (q.rawDual b u ⟨k.1.val,k.2.val⟩ v ^ n k.1.val)⁻¹
    simp only [MonoidHom.inv_apply,MonoidHom.zpow_apply,rawDual,dite_eq_left (q.symm_of_support k.1)]
  | inr k =>
    change (Outside.extend (q.rawDual b u) k.val ^ n k.val.1.val)⁻¹ v =
      q.onCopy b (Outside.place k.val) ((q.rawDual b u (Outside.place k.val) v ^ n k.val.1.val)⁻¹)
    rw [onCopy,q.positive_copy,Outside.extend]
    split <;> simp

open WeylCup
variable [Normal F K] {Λ : Type*} [Group Λ] (a : DiagramRootSymmetry C Λ)
  (ha : R.PreservesRestrictions) (hb : q.Follows b a.positive)
  (hi : q.Isolated b) (j : W →* Λ)
  {M N : Type*} [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N}

abbrev asRoot (ha : R.PreservesRestrictions) (k : R.Place Ω) : DiagramRootSymmetry.Roots C :=
  ⟨R.placeRoot k, R.placeRoot_indivisible ha k⟩

omit [TopologicalSpace U'] in
theorem index_val (i : q.Selected b) : (q.rootIndex b a ha hb i).val =
    if q.copy b (q.allPlace b i.val) then a.orientation.opp (asRoot ha (q.allPlace b i.val))
    else asRoot ha (q.allPlace b i.val) := by
  apply Subtype.ext
  rw [apply_ite Subtype.val]
  rfl

section Geometric
variable {d : Λ →* MulAut Ωˣ} (c : a.orientation.Evaluation d Z)
  (m : (restrict p X).Map (restrict j Z))

/-- The two evaluation identities on the original root of a retained row. -/
structure GeometricEvaluations : Prop where
  coroot : ∀ k : R.Place Ω, R.Retained k.1 → ∀ t,
    m.f₀ (q.rawCoroot b k t ^ n k.1) = c.coroot (asRoot ha k) t
  root : ∀ k : R.Place Ω, R.Retained k.1 → ∀ v,
    r.eval k v = c.root (asRoot ha k) (m.f₁ v)

def geomTransport (ha : R.PreservesRestrictions) (hb : q.Follows b a.positive)
    (hi : q.Isolated b) (he : ∀ w, R.act ((p w).restrictNormal K) = a.act (j w))
    (hs : ∀ w t, Outside.units F Ω (p w) t = d (j w) t)
    (hc : q.GeometricEvaluations b n r a ha j c m) :
    (q.selectGeom b n r hi).positive.Transport
      (TorusEnlargement.ofSigns c.coordinates (fun _ => True) trivial) p j where
  base := m
  index := q.rootIndex b a ha hb
  scalar := hs
  back w i := q.rootIndex_back b a ha hb (p w) (j w) (he w) i
  neg w i := Bool.eq_iff_iff.mpr ((q.allGeom_neg b n r (p w) i.val).trans
    (q.rootIndex_neg b a ha hb (p w) (j w) (he w) i).symm)
  coroot i t := by
    change q.Selected b at i
    change m.f₀ ((q.allGeom b n r).coroot i.val t) = c.coroot (q.rootIndex b a ha hb i).val t
    rw [q.geom_coroot_apply, q.index_val, onCopy]
    split
    · rw [map_inv,c.neg₀,hc.coroot _ i.property]
    · exact hc.coroot _ i.property t
  root i v := by
    change q.Selected b at i
    change (q.allGeom b n r).root i.val v = c.root (q.rootIndex b a ha hb i).val (m.f₁ v)
    rw [q.geom_root_apply, q.index_val, onCopy]
    split
    · rw [c.neg₁,hc.root _ i.property]
    · exact hc.root _ i.property v
end Geometric

section Dual
variable (c : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z)
  (m : (restrict j Z).Map (restrict (MonoidHom.id W) Y))

/-- The degree zero and degree one evaluations on the dual complex both
use inverses, with the multiplicity now in degree one. -/
structure DualEvaluations : Prop where
  coroot : ∀ k : R.Place Ω, R.Retained k.1 → ∀ t,
    m.f₀ (c.coroot (asRoot ha k) t) = (u.eval k t)⁻¹
  root : ∀ k : R.Place Ω, R.Retained k.1 → ∀ v,
    c.root (asRoot ha k) v = (q.rawDual b u k (m.f₁ v) ^ n k.1)⁻¹

omit [Normal F K] in
theorem dualBack (w : W) (i : q.Selected b) :
    (q.selectDual b n u hi).positive.back w i = q.selectedBack b (p w) i :=
  Subtype.ext (q.allDual_back b n u w i.val)

def dualTransport (ha : R.PreservesRestrictions) (hb : q.Follows b a.positive)
    (hi : q.Isolated b) (he : ∀ w, R.act ((p w).restrictNormal K) = a.act (j w))
    (hc : q.DualEvaluations b n u a ha j c m) :
    (TorusEnlargement.ofSigns c.coordinates (fun _ => True) trivial).Transport
      (q.selectDual b n u hi).positive j (MonoidHom.id W) where
  base := m
  index := (q.rootIndex b a ha hb).symm
  scalar _ _ := rfl
  back w i := by
    obtain ⟨k,rfl⟩ := (q.rootIndex b a ha hb).surjective i
    change (q.rootIndex b a ha hb).symm (a.orientation.signs.back (j w) (q.rootIndex b a ha hb k)) =
      (q.selectDual b n u hi).positive.back w ((q.rootIndex b a ha hb).symm (q.rootIndex b a ha hb k))
    rw [Equiv.symm_apply_apply, ← q.rootIndex_back b a ha hb (p w) (j w) (he w),
      Equiv.symm_apply_apply]
    exact (q.dualBack b n u hi w k).symm
  neg w i := by
    obtain ⟨k,rfl⟩ := (q.rootIndex b a ha hb).surjective i
    change a.orientation.signs.neg (j w) (q.rootIndex b a ha hb k) =
      (q.allDual b n u).neg w ((q.rootIndex b a ha hb).symm (q.rootIndex b a ha hb k)).val
    rw [Equiv.symm_apply_apply]
    exact Bool.eq_iff_iff.mpr ((q.rootIndex_neg b a ha hb (p w) (j w) (he w) k).trans
      (q.allDual_neg b n u w k.val).symm)
  coroot i t := by
    obtain ⟨k,rfl⟩ := (q.rootIndex b a ha hb).surjective i
    change m.f₀ (c.coroot (q.rootIndex b a ha hb k).val t) =
      (q.allDual b n u).coroot ((q.rootIndex b a ha hb).symm (q.rootIndex b a ha hb k)).val t
    erw [Equiv.symm_apply_apply,q.dual_coroot_apply,q.index_val,onCopy]
    split
    · rw [c.neg₀,map_inv,hc.coroot _ k.property]
    · exact hc.coroot _ k.property t
  root i v := by
    obtain ⟨k,rfl⟩ := (q.rootIndex b a ha hb).surjective i
    change c.root (q.rootIndex b a ha hb k).val v =
      (q.allDual b n u).root ((q.rootIndex b a ha hb).symm (q.rootIndex b a ha hb k)).val (m.f₁ v)
    erw [Equiv.symm_apply_apply,q.dual_root_apply,q.index_val,onCopy]
    split
    · rw [c.neg₁,hc.root _ k.property]
    · exact hc.root _ k.property v
end Dual

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted

import Langlands.Stabilization.Geometric.ArithmeticBranchTransport

/-! # Transport of principal extension cosets and their barred centres -/

noncomputable section
open Langlands.Global
open scoped Classical Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.Stabilization.Geometric

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

namespace ExtensionMark

variable {W V : Type} [Group W] [Group V] (L : MatrixLGroup W) (R : MatrixLGroup V)

/-- Compatible changes of the matrix and Weil coordinates of an ambient L-group. -/
structure MatrixComparison where
  matrix : ComplexGL L.n ≃* ComplexGL R.n
  continuous : Continuous matrix
  inverse : Continuous matrix.symm
  weil : W ≃* V
  ambient : (matrix.prodCongr weil) '' (L.group : Set _) = (R.group : Set _)

namespace MatrixComparison

variable {L R} (T : MatrixComparison L R)

abbrev pair := T.matrix.prodCongr T.weil

private theorem mem_image_iff {X Y : Type} [Group X] [Group Y] {f : X ≃* Y}
    {s : Set X} {t : Set Y} (h : f '' s = t) (x : X) : f x ∈ t ↔ x ∈ s := by
  rw [← h,f.injective.mem_set_image]

private theorem centralizes {X Y : Type} [Group X] [Group Y] {f : X ≃* Y}
    {s : Set X} {t : Set Y} (h : f '' s = t) (x : X) :
    f x ∈ Subgroup.centralizer t ↔ x ∈ Subgroup.centralizer s := by
  rw [← h,Subgroup.mem_centralizer_iff,Subgroup.mem_centralizer_iff]
  constructor
  · intro hc y hy
    apply f.injective
    rw [map_mul,map_mul]
    exact hc _ ⟨y,hy,rfl⟩
  · rintro hc _ ⟨y,hy,rfl⟩
    rw [← map_mul,← map_mul,hc y hy]

theorem inl (x : ComplexGL L.n) : T.pair (MonoidHom.inl _ W x) =
    MonoidHom.inl _ V (T.matrix x) := Prod.ext rfl (map_one T.weil)

theorem dual_iff (x : ComplexGL L.n) : T.matrix x ∈ R.dual ↔ x ∈ L.dual := by
  change MonoidHom.inl _ V (T.matrix x) ∈ R.group ↔ MonoidHom.inl _ W x ∈ L.group
  rw [← T.inl]
  exact mem_image_iff T.ambient _

theorem dual : T.matrix '' (L.dual : Set _) = (R.dual : Set _) := by
  ext y
  obtain ⟨x,rfl⟩ := T.matrix.surjective y
  rw [T.matrix.injective.mem_set_image]
  exact (T.dual_iff x).symm

theorem center_iff (x : ComplexGL L.n) : T.matrix x ∈ center R ↔ x ∈ center L :=
  and_congr (T.dual_iff x) (centralizes T.dual x)

theorem fixed_map {H : Subgroup (ComplexGL L.n × W)} {K : Subgroup (ComplexGL R.n × V)}
    (h : T.pair '' (H : Set _) = (K : Set _)) :
    (fixed H).map T.matrix.toMonoidHom = fixed K := by
  ext y
  obtain ⟨x,rfl⟩ := T.matrix.surjective y
  change T.matrix x ∈ T.matrix '' (fixed H : Set _) ↔ _
  rw [T.matrix.injective.mem_set_image]
  have h₁ := mem_image_iff h (MonoidHom.inl _ W x)
  have h₂ := centralizes h (MonoidHom.inl _ W x)
  rw [T.inl] at h₁ h₂
  exact (and_congr h₁ h₂).symm

theorem order_eq {H : Subgroup (ComplexGL L.n × W)} {K : Subgroup (ComplexGL R.n × V)}
    (h : T.pair '' (H : Set _) = (K : Set _)) : order L H = order R K := by
  have he := Subgroup.relIndex_map_map_of_injective (fixed L.group) (fixed H)
    (f := T.matrix.toMonoidHom) T.matrix.injective
  rw [T.fixed_map T.ambient,T.fixed_map h] at he
  exact he.symm

theorem coset_eq (s : ComplexGL L.n) (t : ComplexGL R.n)
    (h : T.matrix s ∈ (fun z => t * z) '' (center R : Set _)) :
    T.matrix '' ((fun z => s * z) '' (center L : Set _)) =
      (fun z => t * z) '' (center R : Set _) := by
  obtain ⟨u,hu,he⟩ := h
  ext y
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,(center R).mul_mem hu ((T.center_iff z).mpr hz),
      by rw [map_mul,← he,mul_assoc]⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨v,hv⟩ := T.matrix.surjective (u⁻¹ * z)
    have hm : v ∈ center L := (T.center_iff v).mp (hv.symm ▸
      (center R).mul_mem ((center R).inv_mem hu) hz)
    exact ⟨_,⟨v,hm,rfl⟩,by rw [map_mul,hv,← he,mul_assoc,mul_inv_cancel_left]⟩

theorem component (s : ComplexGL L.n) (t : ComplexGL R.n)
    (h : T.matrix s ∈ (fun z => t * z) '' (center R : Set _)) :
    T.matrix '' connectedComponentIn {g | g ∈ L.dual ∧ s * g = g * s} 1 =
      connectedComponentIn {g | g ∈ R.dual ∧ t * g = g * t} 1 := by
  let f : ComplexGL L.n ≃ₜ ComplexGL R.n := ⟨T.matrix.toEquiv,T.continuous,T.inverse⟩
  have h₁ : (1 : ComplexGL L.n) ∈ {g | g ∈ L.dual ∧ s * g = g * s} :=
    ⟨L.dual.one_mem, by simp⟩
  refine (f.image_connectedComponentIn h₁).trans ?_
  change connectedComponentIn (T.matrix '' _) (T.matrix 1) = _
  rw [map_one]
  congr 1
  ext y
  obtain ⟨g,rfl⟩ := T.matrix.surjective y
  rw [T.matrix.injective.mem_set_image,Set.mem_ofPred,Set.mem_ofPred,
    T.dual_iff]
  apply and_congr_right
  intro hg
  obtain ⟨u,hu,he⟩ := h
  rw [← T.matrix.injective.eq_iff,map_mul,map_mul,← he,mul_assoc,
    ← Subgroup.mem_centralizer_iff.mp hu.2 _ ((T.dual_iff g).mpr hg),
    ← mul_assoc,← mul_assoc,mul_left_inj]

end MatrixComparison
end ExtensionMark

namespace UnramifiedLeviSystem.PrincipalModel

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {q : FinitePlace F} {U : UnramifiedLeviSystem.{0,0,0}} {a b : U.StableEntry}
    {ha : U.QuasiSplit a.1} {hb : U.QuasiSplit b.1}
    (P : PrincipalModel q a ha) (Q : PrincipalModel q b hb)

abbrev representative (i : U.Ext a.1 (U.trivial a.1 ha)) : ComplexGL P.J.ambientL.n :=
  (P.list.datum i).datum.s

theorem representative_mem (i) : P.representative i ∈ P.coset i :=
  ⟨1,(center P.J.ambientL).one_mem,mul_one _⟩

/-- The two lists meet each other on semisimple elements. The comparison
on groups is required only for the ambient and Levi embeddings. -/
structure CosetTransport extends ExtensionMark.MatrixComparison P.J.ambientL Q.J.ambientL where
  levi : (matrix.prodCongr weil) '' (P.ι.embedded : Set _) = (Q.ι.embedded : Set _)
  forward : ∀ i, ∃ j, matrix (P.representative i) ∈ Q.coset j
  backward : ∀ j, ∃ i, matrix (P.representative i) ∈ Q.coset j

namespace CosetTransport

variable {P Q} (T : P.CosetTransport Q)

theorem image_eq {i j} (h : T.matrix (P.representative i) ∈ Q.coset j) :
    T.matrix '' P.coset i = Q.coset j :=
  T.toMatrixComparison.coset_eq (P.representative i) (Q.representative j) h

theorem image_mem (s : ↥(Set.range P.coset)) : T.matrix '' s.val ∈ Set.range Q.coset := by
  obtain ⟨_,i,rfl⟩ := s
  obtain ⟨j,hj⟩ := T.forward i
  exact ⟨j,(T.image_eq hj).symm⟩

def move : ↥(Set.range P.coset) ≃ ↥(Set.range Q.coset) :=
  Equiv.ofBijective (fun s => ⟨_,T.image_mem s⟩) (by
    constructor
    · intro s t h
      exact Subtype.ext (T.matrix.injective.image_injective (congrArg Subtype.val h))
    · rintro ⟨_,j,rfl⟩
      obtain ⟨i,hi⟩ := T.backward j
      exact ⟨P.cosets i,Subtype.ext (T.image_eq hi)⟩)

theorem move_iff (i j) : T.move (P.cosets i) = Q.cosets j ↔
    T.matrix (P.representative i) ∈ Q.coset j := by
  refine ⟨fun h => ?_, fun h => Subtype.ext (T.image_eq h)⟩
  have he : T.matrix '' P.coset i = Q.coset j := congrArg Subtype.val h
  rw [← he]
  exact Set.mem_image_of_mem _ (P.representative_mem i)

theorem principal : 1 ∈ (T.move (P.cosets (U.self a.1 ha))).val :=
  ⟨1,P.self,map_one T.matrix⟩

theorem group_image {i j} (h : T.matrix (P.representative i) ∈ Q.coset j) :
    T.pair '' (P.list.datum i).datum.group.carrier =
      (Q.list.datum j).datum.group.carrier := by
  let H : Subgroup (ComplexGL P.J.ambientL.n) := (P.list.datum i).datum.dual
  let K : Subgroup (ComplexGL Q.J.ambientL.n) := (Q.list.datum j).datum.dual
  have hd : T.matrix '' (H : Set _) = (K : Set _) := by
    exact (congrArg (Set.image T.matrix) (P.list.datum i).datum.dual_eq).trans
      ((T.toMatrixComparison.component (P.representative i) (Q.representative j) h).trans
        (Q.list.datum j).datum.dual_eq.symm)
  have he : T.pair '' (MonoidHom.inl _ P.J.M.W '' (H : Set _)) =
      MonoidHom.inl _ Q.J.M.W '' (K : Set _) := by
    rw [← hd,Set.image_image,Set.image_image]
    exact congrArg (fun f => f '' (H : Set _)) (funext T.toMatrixComparison.inl)
  refine (congrArg (Set.image T.pair) (P.list.incidence i).2.2).trans ?_
  refine Eq.trans ?_ (Q.list.incidence j).2.2.symm
  exact (Set.image_mul T.pair).trans (congrArg₂ (· * ·) he T.levi)

theorem orders (i j) (h : T.move (P.cosets i) = Q.cosets j) :
    barredCentreOrder (P.list.datum i).datum = barredCentreOrder (Q.list.datum j).datum :=
  T.toMatrixComparison.order_eq (H := (P.list.datum i).datum.group)
    (K := (Q.list.datum j).datum.group) (T.group_image ((T.move_iff i j).mp h))

end CosetTransport
end UnramifiedLeviSystem.PrincipalModel
end Langlands.Stabilization.Geometric

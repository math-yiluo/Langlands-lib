import Langlands.Representation.CuspidalInduction.Connected
/-! Normalizer representatives of a relative position. The two
connected changes of apartment fix the required endpoints, so the
double coset is taken inside the connected point subgroup. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.Connected
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G}

def two (D : ParahoricBuildingData G) (x y : D.ReducedBuilding) : Subgroup (rationalPoints G) :=
  K D x ⊓ D.fixer y

theorem in_two {x y : D.ReducedBuilding} {a : rationalPoints G} :
    a ∈ two D x y ↔ a ∈ K D x ∧ a • y = y := and_congr_right fun _ => D.mem_fixer

theorem right_coset {x y : D.ReducedBuilding} {n m : rationalPoints G}
    (hn : n ∈ K D x) (hm : m ∈ K D x) (e : n • y = m • y) :
    n⁻¹ * m ∈ two D x y :=
  (in_two).mpr ⟨(K D x).mul_mem ((K D x).inv_mem hn) hm,by rw [mul_smul,← e,inv_smul_smul]⟩

variable (tr : Transport D)
include tr

theorem normalizer {A B : Set D.ReducedBuilding}
    (ha : D.IsApartment A) (hb : D.IsApartment B)
    {x y : D.ReducedBuilding} (hx : x ∈ B ∩ A) (hy : y ∈ B ∩ A)
    {m : rationalPoints G} (hm : m ∈ K D x) (hz : m • y ∈ B) :
    ∃ n ∈ K D x, n • A = A ∧
      (∃ a ∈ two D x y, a • B = A ∧ n • y = a • (m • y)) ∧
      (∃ d ∈ two D x y, ∃ e ∈ two D x y, d*n*e = m) := by
  obtain ⟨a,haK,carry,fix⟩ := carries tr hb ha hx
  have am := (K D x).mul_mem haK hm
  have fixed := ((belongs D).mp am).2
  have mem : x ∈ ((a*m) • A) ∩ A :=
    ⟨⟨x,hx.2,fixed⟩,hx.2⟩
  obtain ⟨b,hbK,back,still⟩ := carries tr
    (ValuationBuildingData.IsApartment.smul D.toValuationBuildingData ha (a*m)) ha mem
  have az : (a*m) • y ∈ A := by
    rw [mul_smul,← carry]
    exact Set.smul_mem_smul_set hz
  let n := b*(a*m)
  have hn : n ∈ K D x := (K D x).mul_mem hbK am
  have eq : n • y = (a*m) • y := by
    rw [show n = b*(a*m) from rfl,mul_smul]
    exact still _ ⟨Set.smul_mem_smul_set hy.2,az⟩
  have atwo : a ∈ two D x y := in_two.mpr ⟨haK,fix y hy⟩
  refine ⟨n,hn,by rw [show n = b*(a*m) from rfl,mul_smul,back],
    ⟨a,atwo,carry,eq.trans (mul_smul _ _ _)⟩,
    a⁻¹,(two D x y).inv_mem atwo,_,right_coset hn am eq,?_⟩
  group

theorem standard_rep {B : Set D.ReducedBuilding}
    (hb : D.IsApartment B)
    {x y : D.Apartment} (hx : D.apartmentMap x ∈ B)
    (hy : D.apartmentMap y ∈ B)
    {m : rationalPoints G} (hm : m ∈ K D (D.apartmentMap x))
    (hz : m • D.apartmentMap y ∈ B) :
    let X := D.apartmentMap x
    let Y := D.apartmentMap y
    ∃ n : normalizerPoints D.i, n.val ∈ K D X ∧ n • x = x ∧
      (∃ a ∈ two D X Y, a • B = D.apartmentImage ∧
        D.apartmentMap (n • y) = a • (m • Y)) ∧
      ∃ d ∈ two D X Y, ∃ e ∈ two D X Y, d*n.val*e = m := by
  obtain ⟨n,hn,na,⟨a,hat,ab,eq⟩,dc⟩ := normalizer tr
    D.isApartment_apartmentImage hb ⟨hx,⟨x,rfl⟩⟩ ⟨hy,⟨y,rfl⟩⟩ hm hz
  have nmem := D.toValuationBuildingData.hasNormalizerApartmentStabilizer_iff.mp
    tr.normalizer n na
  let r : normalizerPoints D.i := ⟨n,nmem⟩
  refine ⟨r,hn,?_,⟨a,hat,ab,?_⟩,dc⟩
  · apply tr.injective
    rw [← D.normalizer_smul_apartmentMap]
    exact ((belongs D).mp hn).2
  rw [← D.normalizer_smul_apartmentMap]
  exact eq

end CuspidalInduction.Connected

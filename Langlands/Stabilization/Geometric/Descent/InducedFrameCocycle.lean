import Langlands.Stabilization.Geometric.Descent.CentralQuotientComponent
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.GaloisCocycleConstruction
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Rational.SimplyConnectedBorelTorusCocycles
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois

/-! # Induced torus cocycles and equality of projected frame classes -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme

variable {F : Type u} [Field F] [CharZero F]
    {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {M N : GroupScheme (Spec (CommRingCat.of F))}

open GaloisPoint GaloisCocycleFiniteRecovery in
/-- Hilbert 90 for locally constant cocycles in the geometric points of an
    induced torus, in the convention of `Frame.SameImage`. -/
theorem induced_coboundary (hZ : IsInducedTorus Z)
    (c : Field.absoluteGaloisGroup F → (barSpec F ⟶ Z.toGrp.X)) (hl : IsLocallyConstant c)
    (hc : ∀ σ τ, c (σ * τ) = c σ * (galArrow σ ≫ c τ)) :
    ∃ g : barSpec F ⟶ Z.toGrp.X, ∀ σ, c σ = g * (galArrow σ ≫ g)⁻¹ := by
  let K := AlgebraicClosure F
  let G := Z.toGrp
  let := hZ.isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom G.X.hom
  have h1 : c 1 = 1 := by
    have h := hc 1 1
    rw [one_mul, galArrow, GaloisCocycle.arrow_one, Category.id_comp] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  have hopen : IsOpen (c ⁻¹' {1}) := hl _
  obtain ⟨D, hD, hd⟩ := (krullTopology_mem_nhds_one_iff F K _).mp (hopen.mem_nhds h1)
  obtain ⟨E, hfin, hgal, hE⟩ := exists_finite_galois_trivial (K := K) (k := F) c
    ⟨D, hD, fun _ h => hd h⟩
  let d := value G c hc E hE
  let ξ := GaloisCocycle.ofValues d (value_mul G c hc E hE)
  let : Surjective (GaloisCocycle.cover F E).hom := (fieldExtension_fpqc F E).1
  let : Flat (GaloisCocycle.cover F E).hom := (fieldExtension_fpqc F E).2.1
  let : IsAffineHom (GaloisCocycle.cover F E).hom := inferInstanceAs (IsAffineHom (algebraBaseMap F E))
  have ht : ξ.IsTrivial := Cocycle.isTrivial_of_isInducedTorus ξ hZ
  obtain ⟨g, hg⟩ := (GaloisCocycle.isTrivial_iff ξ).mp ht
  refine ⟨relativeExtend F E K G g, fun σ => ?_⟩
  have h := hg (AlgEquiv.restrictNormal σ E)
  rw [show ξ = GaloisCocycle.ofValues d (value_mul G c hc E hE) from rfl,
    GaloisCocycle.value_ofValues] at h
  have he := congrArg (relativeExtend F E K G) h
  rw [map_mul, map_inv, relativeExtend_conjugate] at he
  exact (extend_value G c hc E hE σ).symm.trans he

namespace FramePoints

/-- The continuous cocycle condition in the geometric points of a group. -/
def Crossed (M : GroupScheme (Spec (CommRingCat.of F)))
    (c : Field.absoluteGaloisGroup F → (barSpec F ⟶ M.X)) : Prop :=
  IsLocallyConstant c ∧ ∀ σ τ, c (σ * τ) = c σ * (galArrow σ ≫ c τ)

variable {c d : Field.absoluteGaloisGroup F → (barSpec F ⟶ M.X)}

omit [CharZero F] in
theorem Crossed.map (hc : Crossed M c) (p : M ⟶ N) :
    Crossed N (fun σ => c σ ≫ p.hom.hom) := by
  refine ⟨hc.1.comp (· ≫ p.hom.hom), fun σ τ => ?_⟩
  dsimp only
  rw [hc.2, MonObj.mul_comp, Category.assoc]

omit [CharZero F] in
theorem Crossed.twist (hc : Crossed M c) (hM : IsConnectedReductive M) (g : barSpec F ⟶ M.X) :
    Crossed M (fun σ => g * c σ * (galArrow σ ≫ g)⁻¹) := by
  let := hM.isAffineHom
  let := hM.smooth
  have hl : IsLocallyConstant (fun σ : Field.absoluteGaloisGroup F => galArrow σ ≫ g) :=
    Endoscopy.LocalDuality.InnerFormGalois.isLocallyConstant_smul
      (F := F) (K := AlgebraicClosure F) (G := M) g
  refine ⟨hc.1.comp₂ hl (fun x y => g * x * y⁻¹), fun σ τ => ?_⟩
  dsimp only
  rw [hc.2, show galArrow (σ * τ) = galArrow σ ≫ galArrow τ from
    GaloisCocycle.arrow_mul F (AlgebraicClosure F) σ τ]
  simp only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
  group

variable {z : Z.toGrp ⟶ M} {q : M ⟶ N}

/-- Equal projected cocycles differ by the coboundary of a central point. -/
theorem Crossed.discrepancy (hc : Crossed M c) (hd : Crossed M d)
    (h : CentralQuotient z q) (he : ∀ σ, d σ ≫ q.hom.hom = c σ ≫ q.hom.hom) :
    ∃ t : barSpec F ⟶ M.X, ∀ σ, d σ = t * c σ * (galArrow σ ≫ t)⁻¹ := by
  classical
  let := h.closed.mono_overHom
  have hex (σ) : ∃ y : barSpec F ⟶ Z.toGrp.X, y ≫ z.hom.hom = d σ * (c σ)⁻¹ := by
    change d σ * (c σ)⁻¹ ∈ (SubgroupFunctor.range z).carrier (barSpec F)
    rw [← h.quotient.2.2.2, mem_range_kernelι_iff, MonObj.mul_comp, GrpObj.inv_comp,
      he, mul_inv_cancel]
  choose e he' using hex
  have hl : IsLocallyConstant e := by
    let j : (barSpec F ⟶ Z.toGrp.X) → (barSpec F ⟶ M.X) := (· ≫ z.hom.hom)
    have hj : Function.Injective j := fun _ _ => (cancel_mono z.hom.hom).mp
    have hf : e = fun σ => Function.invFun j (d σ * (c σ)⁻¹) := by
      funext σ
      rw [← he' σ]
      exact (Function.leftInverse_invFun hj (e σ)).symm
    rw [hf]
    exact (hd.1.comp₂ hc.1 (fun x y => x * y⁻¹)).comp (Function.invFun j)
  have hd' (σ) : (e σ ≫ z.hom.hom) * c σ = d σ := by rw [he', inv_mul_cancel_right]
  have hmul (σ τ) : e (σ * τ) = e σ * (galArrow σ ≫ e τ) := by
    apply (cancel_mono z.hom.hom).mp
    apply mul_right_cancel (b := c (σ * τ))
    have hcomm := commute_of_mem_center (h.central _ (galArrow σ ≫ e τ)) (c σ)
    rw [hd', hd.2, hc.2, MonObj.mul_comp, mul_assoc, ← mul_assoc _ (c σ), hcomm.eq,
      mul_assoc (c σ), ← mul_assoc, hd', Category.assoc, ← MonObj.comp_mul, hd']
  obtain ⟨g, hg⟩ := induced_coboundary h.induced e hl hmul
  refine ⟨g ≫ z.hom.hom, fun σ => ?_⟩
  have hcomm := commute_of_mem_center (h.central _ (galArrow σ ≫ g)) (c σ)
  rw [← hd' σ, hg, MonObj.mul_comp, GrpObj.inv_comp, mul_assoc, hcomm.inv_left.eq,
    ← mul_assoc, Category.assoc]

end FramePoints

open FramePoints

/-- Passing to the quotient neither identifies distinct frame classes nor
separates equal ones in the image of the simply connected cohomology. -/
theorem ComponentQuotient.sameImage_iff {C : Component F} {z : Z.toGrp ⟶ C.G}
    (A : ComponentQuotient C z)
    {c d : Field.absoluteGaloisGroup F → (barSpec F ⟶ C.sc.X)}
    (hc : Frame.IsCocycle C c) (hd : Frame.IsCocycle C d) :
    Frame.SameImage A.component c d ↔ Frame.SameImage C c d := by
  constructor
  · rintro ⟨a, ha⟩
    have h := A.central
    obtain ⟨g, hg⟩ := inducedTorusQuotientPointSurjectivity F (AlgebraicClosure F) Z C.G
      A.group z A.map h.induced h.closed h.central h.source h.target h.quotient a
    change g ≫ A.map.hom.hom = a at hg
    have hc' : Crossed C.G (fun σ => C.project (c σ)) :=
      Crossed.map (M := C.sc) (c := c) hc (C.π ≫ C.d)
    have hd' : Crossed C.G (fun σ => C.project (d σ)) :=
      Crossed.map (M := C.sc) (c := d) hd (C.π ≫ C.d)
    have he (σ) : C.project (d σ) ≫ A.map.hom.hom =
        (g * C.project (c σ) * (galArrow σ ≫ g)⁻¹) ≫ A.map.hom.hom := by
      rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, hg,
        ← A.project, ← A.project, ha]
    obtain ⟨t, ht⟩ := (hc'.twist h.source g).discrepancy hd' h he
    refine ⟨t * g, fun σ => ?_⟩
    rw [ht σ, MonObj.comp_mul]
    group
  · rintro ⟨g, hg⟩
    refine ⟨g ≫ A.map.hom.hom, fun σ => ?_⟩
    rw [A.project, A.project, hg, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp,
      Category.assoc]

end Langlands.Stabilization.Geometric.Descent

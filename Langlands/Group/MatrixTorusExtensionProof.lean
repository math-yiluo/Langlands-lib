import Langlands.Group.MatrixTorusExtension.Rigidity
import Langlands.GroupScheme.Rational.RealCompactMatrixNormalizerRestriction
import Langlands.GroupScheme.Rational.MatrixEntryBoundedCompactness

/-! # Extending root-preserving inclusions of maximal tori -/
noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.Parameter
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Endoscopy.Weighted.LatticeExponential (Dual)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Group.MatrixTorusExtension
variable {n n₁ : ℕ} {Y Y₁ : Type} [AddCommGroup Y] [AddCommGroup Y₁]
  {H : Subgroup (ComplexGL n)} {j : Dual Y →* ComplexGL n}
  {H₁ : Subgroup (ComplexGL n₁)} {j₁ : Dual Y₁ →* ComplexGL n₁}
  {f : Y₁ →ₗ[ℤ] Y}

namespace Model
variable (A : Model H j)

def equiv : rationalPoints A.G ≃* H :=
  let m := A.ρ.rationalMatrix.codRestrict H fun _ => A.hrange.le ⟨_,rfl⟩
  MulEquiv.ofBijective m ⟨fun _ _ h => A.ρ.rationalMatrix_injective (congrArg Subtype.val h),
    fun x => by
      obtain ⟨y,hy⟩ := A.hrange.ge x.property
      exact ⟨y,Subtype.ext hy⟩⟩

theorem val_equiv (x) : (A.equiv x).val = A.ρ.rationalMatrix x := rfl

theorem matrix_symm (x : H) : A.ρ.rationalMatrix (A.equiv.symm x) = x.val :=
  congrArg Subtype.val (A.equiv.apply_symm_apply x)

local instance affineScheme : IsAffine A.G.X.left := isAffine_of_isAffineHom A.G.X.hom

theorem symm_closed :
    letI : TopologicalSpace (rationalPoints A.G) := rationalPointTopology ℂ A.G.X
    IsClosedEmbedding A.equiv.symm := by
  let : TopologicalSpace (rationalPoints A.G) := rationalPointTopology ℂ A.G.X
  have hr := A.ρ.isClosedEmbedding_rationalMatrix A.hρ
  have hc : Continuous A.equiv := hr.continuous.subtype_mk _
  have hd : Continuous A.equiv.symm := hr.isEmbedding.continuous_iff.mpr (by
    rw [show A.ρ.rationalMatrix ∘ A.equiv.symm = Subtype.val from funext A.matrix_symm]
    exact continuous_subtype_val)
  exact (show H ≃ₜ rationalPoints A.G from ⟨A.equiv.symm.toEquiv,hd,hc⟩).isClosedEmbedding

theorem conjugate {g : ComplexGL n} (hg : g ∈ Subgroup.normalizer (H : Set _)) :
    ∃ a : A.G ≅ A.G, ∀ x : rationalPoints A.G,
      A.ρ.rationalMatrix (rationalPoints.map a.hom x) = g * A.ρ.rationalMatrix x * g⁻¹ := by
  have : IsReduced A.G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ A.G.X.hom
  apply RealCompactForm.exists_normalizer_iso A.ρ A.hρ
  rw [A.hrange]
  exact hg

end Model

namespace Cover
variable {A : Model H j} {B : Model H₁ j₁} (P : Cover A B f)

def matrix : H →* ComplexGL n₁ :=
  B.ρ.rationalMatrix.comp ((rationalPoints.map P.emb).comp A.equiv.symm.toMonoidHom)

theorem matrix_eq (x : H) : P.matrix x =
    B.ρ.rationalMatrix (rationalPoints.map P.emb (A.equiv.symm x)) := rfl

theorem matrix_closed (hf : Function.Surjective f) : IsClosedEmbedding P.matrix := by
  have : IsAffine A.G.X.left := isAffine_of_isAffineHom A.G.X.hom
  let : TopologicalSpace (rationalPoints A.G) := rationalPointTopology ℂ A.G.X
  have hρ : IsClosedSubgroup (B.ρ.restrict P.emb) := (P.closed hf).comp B.hρ
  have h := ((B.ρ.restrict P.emb).isClosedEmbedding_rationalMatrix hρ).comp A.symm_closed
  have he : (B.ρ.restrict P.emb).rationalMatrix ∘ A.equiv.symm = ⇑P.matrix :=
    funext fun x => B.ρ.rationalMatrix_restrict P.emb (A.equiv.symm x)
  rwa [he] at h

theorem matrix_torus (z : Dual Y) (hz : j z ∈ H) :
    P.matrix ⟨_,hz⟩ = j₁ (z.comp f.toAddMonoidHom.toMultiplicative) := by
  have h : A.equiv.symm ⟨_,hz⟩ = rationalPoints.map A.i (A.e z) := by
    apply A.ρ.rationalMatrix_injective
    rw [A.matrix_symm,A.he]
  rw [P.matrix_eq,h,P.points,B.he]

theorem matrix_generate (y : ComplexGL n₁) (hy : y ∈ H₁) :
    ∃ (c : ↥(H₁ ⊓ Subgroup.centralizer (H₁ : Set _))) (x : H), y = c.val * P.matrix x := by
  obtain ⟨u,rfl⟩ := B.hrange.ge hy
  obtain ⟨c,hc,x,rfl⟩ := P.generate u
  refine ⟨⟨B.ρ.rationalMatrix c,B.hrange.le ⟨_,rfl⟩,Subgroup.mem_centralizer_iff.mpr ?_⟩,
    A.equiv x,?_⟩
  · intro z hz
    obtain ⟨v,rfl⟩ := B.hrange.ge hz
    exact ((hc v).map B.ρ.rationalMatrix).symm.eq
  · rw [map_mul,P.matrix_eq,MulEquiv.symm_apply_apply]

theorem matrix_conjugate (hj : IsChart H j) (g : ComplexGL n) (g₁ : ComplexGL n₁)
    (hg : g ∈ Subgroup.normalizer (H : Set _)) (ht : g ∈ Subgroup.normalizer (j.range : Set _))
    (hg₁ : g₁ ∈ Subgroup.normalizer (H₁ : Set _)) (hc : Compatible j j₁ f g g₁) :
    ∃ t : H, ∀ h h' : H, g * h.val * g⁻¹ = h'.val →
      g₁ * P.matrix h * g₁⁻¹ = P.matrix (t * h' * t⁻¹) := by
  obtain ⟨a,ha⟩ := A.conjugate (Subgroup.inv_mem _ hg)
  obtain ⟨b,hb⟩ := B.conjugate hg₁
  let u := a.hom ≫ P.emb ≫ b.hom
  have hu (x) : B.ρ.rationalMatrix (rationalPoints.map u x) =
      g₁ * B.ρ.rationalMatrix (rationalPoints.map P.emb (rationalPoints.map a.hom x)) * g₁⁻¹ := by
    unfold u
    rw [map_comp,map_comp,hb]
  have htor (z) : rationalPoints.map u (rationalPoints.map A.i (A.e z)) =
      rationalPoints.map P.emb (rationalPoints.map A.i (A.e z)) := by
    have hm := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ ht) (j z)).mp
      (show j z ∈ j.range from ⟨_,rfl⟩)
    obtain ⟨w,hw⟩ := hm
    have hw' : rationalPoints.map a.hom (rationalPoints.map A.i (A.e z)) =
        rationalPoints.map A.i (A.e w) := by
      apply A.ρ.rationalMatrix_injective
      rw [ha,A.he,A.he,hw]
    obtain ⟨v,hwv,hv⟩ := hc w
    have hvz : v = z := hj.2.2.2.1 (by rw [← hwv,hw,inv_inv]; group)
    subst v
    apply B.ρ.rationalMatrix_injective
    rw [hu,hw',P.points,P.points,B.he,B.he]
    exact hv
  obtain ⟨t,ht'⟩ := P.unique u htor
  refine ⟨A.equiv t,fun h h' hh => ?_⟩
  have hh' : rationalPoints.map a.hom (A.equiv.symm h') = A.equiv.symm h := by
    apply A.ρ.rationalMatrix_injective
    rw [ha,A.matrix_symm,A.matrix_symm,← hh,inv_inv]
    group
  have he := hu (A.equiv.symm h')
  rw [hh',ht'] at he
  rw [P.matrix_eq,P.matrix_eq,map_mul A.equiv.symm,map_mul A.equiv.symm,
    map_inv A.equiv.symm,MulEquiv.symm_apply_apply]
  exact he.symm

end Cover

/-- A compatible root-preserving inclusion of self-centralizing tori extends to a closed
embedding, generating the target with its centre and respecting conjugation up to an
inner automorphism of the source. -/
theorem extension : ExtensionStatement := by
  intro n n₁ Y Y₁ _ _ _ _ _ _ H H₁ j j₁ hj hj₁ f hf hr hn
  obtain ⟨A⟩ := hj.model
  obtain ⟨B⟩ := hj₁.model
  obtain ⟨P⟩ := A.cover B hj hf hr hn
  refine ⟨P.matrix,P.matrix_closed hf,?_,P.matrix_torus,P.matrix_generate,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact B.hrange.le ⟨_,rfl⟩
  · exact fun g g₁ hg ht hg₁ _ => P.matrix_conjugate hj g g₁ hg ht hg₁

end Langlands.Group.MatrixTorusExtension

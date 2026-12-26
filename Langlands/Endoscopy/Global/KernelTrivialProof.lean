import Langlands.Endoscopy.Global.KernelCharacter
import Langlands.GroupScheme.Torus.MaximalSelfCentralizingDescent
import Langlands.GroupScheme.Torus.CentralRigidityReduction
import Langlands.GroupScheme.Torus.RelativeHenselianSplitting
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.Endoscopy.Data.OutProof
import Langlands.Group.MatrixGroupCharacter

/-! # The kernel parameter is trivial on the endoscopic dual group

A proof of `Realization.Auxiliary.KernelTrivialStatement`: the composite
`Ĝ' → Ĝ̃' → Ĉ'` of `ξ̃'` with a natural extension `P` of the map dual to the inclusion of the
kernel `C̃' → G̃'` is trivial. On the image of a dual maximal torus `T̂'` it is dual to the
composite `C̃' → T̃' → T'`, which is trivial because `C̃' → G̃' → G'` is trivial; and a continuous
character of the connected, polynomially defined group `Ĝ'` that is trivial on the elements
commuting with `T̂'` is trivial. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.TransferFactor (dualAct cocharacterMap)
open Multiplicative

set_option autoImplicit false

namespace Langlands.Endoscopy.Global.Realization.Auxiliary

/-- The action of `1 ∈ W` on `T̂` is the identity. -/
theorem dualAct_one_apply {W : Type*} [Group W] {Γ : Type*} [Group Γ] (q : W →* Γ)
    {Y : Type*} [AddCommGroup Y] (ρ : Representation ℤ Γ Y) (t : Multiplicative Y →* ℂˣ) :
    dualAct q ρ 1 t = t := by
  ext y
  simp [dualAct]

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum} {R : Realization D}

/-- The embedding `C̃' → G̃'` of the kernel composed with the projection `G̃' → G'` is the
trivial homomorphism. -/
theorem kernel_embed_comp_map (A : R.Auxiliary) (i : A.H.Index) :
    A.extension.globalKernel.embed i ≫ A.extension.map i = 0 := by
  have hq := A.extension.quotient i
  rw [← A.extension.kernel_eq] at hq
  apply Grp.hom_ext
  change (A.extension.globalKernel.embed i ≫ A.extension.map i).hom.hom = 1
  rw [Grp.comp_hom_hom]
  apply (mem_range_kernelι_iff (A.extension.map i) _).mp
  rw [hq.2.2.2]
  exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩

/-- An element `g` of `Ĝ'` gives the element `(g, 1)` of `𝒢'`. -/
theorem mem_group_of_mem_dual {g : ComplexGL S.L.untwisted.n} (hg : g ∈ D.datum.dual) :
    (g, (1 : S.W)) ∈ D.datum.group := hg

/-- `P ∘ ξ̃'` on `Ĝ'`, as a homomorphism to `Ĉ'`. -/
def dualHom (A : R.Auxiliary) (P : A.KernelProjection) : D.datum.dual →* DualTorus F A.Kernel :=
  MonoidHom.mk'
    (fun g => P.map (A.embeddingPoint ⟨((g : ComplexGL _), 1), mem_group_of_mem_dual g.2⟩))
    (fun g h => by
      have e : (⟨(((g * h : D.datum.dual) : ComplexGL _), (1 : S.W)),
          mem_group_of_mem_dual (g * h).2⟩ : D.datum.group) =
          ⟨((g : ComplexGL _), 1), mem_group_of_mem_dual g.2⟩ *
            ⟨((h : ComplexGL _), 1), mem_group_of_mem_dual h.2⟩ :=
        Subtype.ext (Prod.ext rfl (mul_one (1 : S.W)).symm)
      rw [e, A.embeddingPoint_mul, P.cocycle, A.embeddingPoint_snd]
      exact congrArg _ (dualAct_one_apply _ _ _))

/-- The value of `dualHom A P` at `g` is `P(ξ̃'(g, 1))`. -/
theorem dualHom_apply (A : R.Auxiliary) (P : A.KernelProjection) (g : D.datum.dual) :
    dualHom A P g =
      P.map (A.embeddingPoint ⟨((g : ComplexGL _), 1), mem_group_of_mem_dual g.2⟩) := rfl

/-- Each coordinate of `dualHom A P` is continuous. -/
theorem continuous_dualHom (A : R.Auxiliary) (P : A.KernelProjection)
    (y : DualLattice F A.Kernel) : Continuous fun g => (dualHom A P g (ofAdd y) : ℂ) := by
  have hc : Continuous fun g : D.datum.dual =>
      (⟨((g : ComplexGL _), (1 : S.W)), mem_group_of_mem_dual g.2⟩ : D.datum.group) :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  exact (P.continuous y).comp ((A.continuous.subtype_mk _ : Continuous A.embeddingPoint).comp hc)

/-- `P ∘ ξ̃'` is trivial on the image of the dual torus of a maximal torus of `G'`. -/
theorem exists_map_embeddingPoint_dualTorus (A : R.Auxiliary) (P : A.KernelProjection) :
    ∃ b : Choice F R.group.G, ∀ (z : TorusDualPoints b)
      (hz : (R.dualModel.embed b z, (1 : S.W)) ∈ D.datum.group),
      P.map (A.embeddingPoint ⟨_, hz⟩) = 1 := by
  obtain ⟨i, a, b, f, hf, hemb⟩ := A.dual
  obtain rfl := A.subsingleton_index.elim i A.index
  refine ⟨b, fun z hz => ?_⟩
  have hGr := (A.H.component A.index).reductive
  have : Smooth (A.H.component A.index).G.X.hom := hGr.smooth
  have : IsAffineHom (A.H.component A.index).G.X.hom := hGr.isAffineHom
  have hT : RelativeTorus.IsTorus a.torus.toGrp := a.isMaximal.1.relativeTorus
  have ht : IsClosedSubgroup a.inclusion := a.isMaximal.2.1
  have hmax : IsFibrewiseMaximalTorus a.inclusion := a.isMaximal.isFibrewiseMaximalTorus
  have hc : IsCentral (A.extension.globalKernel.embed A.index) :=
    A.extension.globalKernel.central A.index
  let k : A.Kernel ⟶ a.torus := Additive.ofMul (relativeMaximalTorusCentralFactor
    hGr.isReductive hT a.inclusion ht hmax (A.extension.globalKernel.embed A.index) hc)
  have hk : CommGroupScheme.groupHom k ≫ a.inclusion = A.extension.globalKernel.embed A.index :=
    relativeMaximalTorusCentralFactor_comp hGr.isReductive hT a.inclusion ht hmax
      (A.extension.globalKernel.embed A.index) hc
  have h1 : CommGroupScheme.groupHom (k ≫ f) ≫ b.inclusion = 0 := by
    change (CommGroupScheme.groupHom k ≫ CommGroupScheme.groupHom f) ≫ b.inclusion = 0
    rw [Category.assoc, hf, ← Category.assoc, ← Category.assoc, hk, kernel_embed_comp_map,
      Limits.zero_comp]
  have h2 : CommGroupScheme.groupHom (k ≫ f) = 0 := by
    have : IsClosedImmersion b.inclusion.hom.hom.left := b.isMaximal.2.1
    have : Mono b.inclusion.hom.hom := Over.mono_of_mono_left _
    apply Grp.hom_ext
    apply (cancel_mono b.inclusion.hom.hom).mp
    rw [← Grp.comp_hom_hom, h1, ← Grp.comp_hom_hom, Limits.zero_comp]
  set z' := dualPullback a b
    ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f) z with hz'def
  have heq : ((A.embeddingPoint ⟨_, hz⟩ : ComplexGL A.galoisL.n × S.W)) =
      ((A.dualModel A.index).embed a z', 1) :=
    Prod.ext (hemb z hz) (A.lies_over _)
  have hz' : ((A.dualModel A.index).embed a z', (1 : S.W)) ∈
      (A.galoisL.weilPullback S.projection.toMonoidHom).group :=
    heq ▸ (A.embeddingPoint ⟨_, hz⟩).2
  have hpt : A.embeddingPoint ⟨_, hz⟩ = ⟨_, hz'⟩ := Subtype.ext heq
  rw [hpt, P.torus a k hk z' hz']
  refine MonoidHom.ext fun y => ?_
  have h0 : cocharacterMap F (AlgebraicClosure F) k (toAdd y) ≫
      (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f = 0 := by
    change (toAdd y ≫ (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map k) ≫
      (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f = 0
    rw [Category.assoc, ← Functor.map_comp]
    change Additive.ofMul (CommGroupScheme.groupHom (toAdd y) ≫
      (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map
        (CommGroupScheme.groupHom (k ≫ f))) = Additive.ofMul 1
    rw [h2, CentralRigidity.baseChange_map_zero]
    refine congrArg Additive.ofMul (Grp.hom_ext _ _ ?_)
    change (CommGroupScheme.groupHom (toAdd y)).hom.hom ≫ 1 = 1
    exact MonObj.comp_one _
  change z (ofAdd (cocharacterMap F (AlgebraicClosure F) k (toAdd y) ≫
    (CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map f)) = 1
  rw [h0, ofAdd_zero, map_one]

/-- The reduction of the triviality of `P ∘ ξ̃'` on `Ĝ'` to the triviality of continuous
characters of `Ĝ'` that are trivial on the image of a dual torus. -/
theorem map_embeddingPoint_eq_one_of_dual (A : R.Auxiliary) (P : A.KernelProjection)
    (hdual : ∀ (b : Choice F R.group.G) (φ : D.datum.dual →* ℂˣ),
      Continuous (fun g => (φ g : ℂ)) →
      (∀ z (hz : R.dualModel.embed b z ∈ D.datum.dual), φ ⟨_, hz⟩ = 1) → φ = 1)
    (x : D.datum.group) (hx : (x : ComplexGL S.L.untwisted.n × S.W).2 = 1) :
    P.map (A.embeddingPoint x) = 1 := by
  obtain ⟨b, hb⟩ := exists_map_embeddingPoint_dualTorus A P
  have hx' : (x : ComplexGL S.L.untwisted.n × S.W).1 ∈ D.datum.dual := by
    change ((x : ComplexGL S.L.untwisted.n × S.W).1, (1 : S.W)) ∈ D.datum.group
    rw [← hx]
    exact x.2
  have hxe : x = ⟨((x : ComplexGL S.L.untwisted.n × S.W).1, 1), hx'⟩ :=
    Subtype.ext (Prod.ext rfl hx)
  have key : ∀ g, dualHom A P g = 1 := by
    intro g
    refine MonoidHom.ext fun y => ?_
    have h := hdual b ((MonoidHom.eval (ofAdd (toAdd y))).comp (dualHom A P))
      (continuous_dualHom A P (toAdd y)) (fun z hz => DFunLike.congr_fun (hb z hz) _)
    exact DFunLike.congr_fun h g
  rw [hxe]
  exact key ⟨_, hx'⟩

/-- A continuous character of `Ĝ'` trivial on the image of the dual torus embedding of a
maximal torus of `G'` is trivial, given the hypothesis `hlemma`: a continuous character of a
connected, polynomially defined subgroup `H` of `GL_n(ℂ)` that is trivial on the elements of
`H` commuting with a simultaneously diagonalizable subset `T ⊆ H` is trivial. -/
theorem dual_character_trivial
    (hlemma : ∀ {n : ℕ} (H : Subgroup (ComplexGL n)),
      Langlands.Group.AlgebraicMatrixPowers.IsPolynomiallyDefined H →
      IsConnected (H : Set (ComplexGL n)) →
      ∀ (T : Set (ComplexGL n)), T ⊆ H → ∀ (p : ComplexGL n),
      (∀ t ∈ T, ∃ d, ((p * t * p⁻¹ : ComplexGL n) : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal d) →
      ∀ (φ : H →* ℂˣ), Continuous (fun x => (φ x : ℂ)) →
      (∀ g (hg : g ∈ H), (∀ t ∈ T, Commute g t) → φ ⟨g, hg⟩ = 1) → φ = 1)
    (b : Choice F R.group.G) (φ : D.datum.dual →* ℂˣ) (hφ : Continuous fun g => (φ g : ℂ))
    (h1 : ∀ z (hz : R.dualModel.embed b z ∈ D.datum.dual), φ ⟨_, hz⟩ = 1) : φ = 1 := by
  obtain ⟨-, hrange, ⟨p, w, hdiag⟩, hcent, -⟩ := R.dualModel.isDual b
  have hle : R.galoisL.dual ≤ D.datum.dual := le_of_eq R.dual_eq
  have h := hlemma R.galoisL.dual (isPolynomiallyDefined_dual R.dualModel.algebraic)
    R.galoisL.connected ((R.dualModel.embed b).range : Set (ComplexGL R.galoisL.n))
    (fun t ht => hrange ht) p
    (fun t ht => by
      obtain ⟨z, rfl⟩ := MonoidHom.mem_range.mp ht
      exact ⟨_, hdiag z⟩)
    (φ.comp (Subgroup.inclusion hle))
    (hφ.comp (continuous_subtype_val.subtype_mk _))
    (fun g hg hc => by
      have hg' : g ∈ (R.dualModel.embed b).range :=
        hcent.le (Subgroup.mem_inf.mpr
          ⟨hg, Subgroup.mem_centralizer_iff.mpr fun t ht => (hc t ht).symm⟩)
      obtain ⟨z, rfl⟩ := MonoidHom.mem_range.mp hg'
      exact h1 z (hle hg))
  refine MonoidHom.ext fun g => ?_
  exact DFunLike.congr_fun h ⟨g.1, by rw [R.dual_eq]; exact g.2⟩

/-- `Realization.Auxiliary.KernelTrivialStatement` holds: for every auxiliary datum and every
natural extension `P`, the composite `P ∘ ξ̃'` is trivial on `Ĝ'`. -/
theorem kernelTrivial {F : Type} [Field F] [NumberField F] :
    KernelTrivialStatement (F := F) := by
  intro S D R A P x hx
  exact map_embeddingPoint_eq_one_of_dual A P
    (fun b φ hφ h1 => dual_character_trivial
      (fun H hH hconn T hTH p hp φ hφ hcent =>
        Langlands.Group.MatrixGroupCharacter.eq_one_of_trivial_on_centralizer
          H hH hconn T hTH p hp φ hφ hcent) b φ hφ h1) x hx

end Langlands.Endoscopy.Global.Realization.Auxiliary

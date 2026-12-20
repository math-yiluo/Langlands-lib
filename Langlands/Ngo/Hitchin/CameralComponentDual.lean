import Langlands.Ngo.Hitchin.BoundaryDual
import Langlands.Ngo.Hitchin.CameralRepresentation
import Langlands.Ngo.Local.PicardComponentDual

/-! # Fixed characters and the inertia condition for Picard components -/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Multiplicative
open Representation SemidirectProduct
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open scoped CategoryTheory.Obj
universe u w t z r s

namespace Langlands.Ngo.Hitchin

section
variable {I N P H : Type*} [Group I] [AddCommGroup N] [AddCommGroup P] [Group H]
  {ρ : Representation ℤ I N}

/-- Projection of cocharacters given a neutral component calculation. -/
def cocharacterProjection (e : P ≃+ ρ.Coinvariants) : N →+ P :=
  e.symm.toAddMonoidHom.comp (Coinvariants.mk ρ).toAddMonoidHom

theorem cocharacterProjection_surjective (e : P ≃+ ρ.Coinvariants) :
    Function.Surjective (cocharacterProjection e) := by
  intro x
  obtain ⟨n, hn⟩ := Coinvariants.mk_surjective ρ (e x)
  exact ⟨n, (congrArg e.symm hn).trans (e.symm_apply_apply x)⟩

theorem cocharacterProjection_dual (e : P ≃+ ρ.Coinvariants) {F : Type*} [Field F]
    (κ : Multiplicative N →* Fˣ) :
    (∃ χ : Multiplicative P →* Fˣ, χ.comp (cocharacterProjection e).toMultiplicative = κ) ↔
      κ ∈ Local.fixedDualPoints ρ F := by
  let d := Local.coinvariantDualEquiv ρ F
  constructor
  · rintro ⟨χ, rfl⟩
    exact (d (χ.comp e.symm.toAddMonoidHom.toMultiplicative)).property
  · intro hκ
    let χ := d.symm ⟨κ, hκ⟩
    refine ⟨χ.comp e.toAddMonoidHom.toMultiplicative, ?_⟩
    apply MonoidHom.ext
    intro n
    change χ (ofAdd (e (e.symm (Coinvariants.mk ρ n.toAdd)))) = κ n
    rw [e.apply_symm_apply]
    exact DFunLike.congr_fun (congrArg Subtype.val (d.apply_symm_apply ⟨κ, hκ⟩)) n

/-- Multiplicative form of the local projection, allowing component groups
presented as groups before commutativity has been transported. -/
def localCocharacterProjection (e : H ≃* Multiplicative ρ.Coinvariants) :
    Multiplicative N →* H :=
  e.symm.toMonoidHom.comp (Coinvariants.mk ρ).toAddMonoidHom.toMultiplicative

theorem localCocharacterProjection_surjective (e : H ≃* Multiplicative ρ.Coinvariants) :
    Function.Surjective (localCocharacterProjection e) := by
  intro x
  obtain ⟨n, hn⟩ := Coinvariants.mk_surjective ρ (e x).toAdd
  exact ⟨ofAdd n, (congrArg e.symm (congrArg ofAdd hn)).trans (e.symm_apply_apply x)⟩

end

namespace NeutralKernel.Support

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  {J K : CommGroupScheme X.left} {i : J ⟶ K} [IsAffineHom K.X.hom] [Smooth K.X.hom]
  (D : Support (X := X) K) (h : NeutralInclusion i)
  [IrreducibleSpace X.left] [NoetherianSpace X.left]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- With neutral components computed by monodromy coinvariants, the full
dual image is given by fixed points and the reflection condition for inertia.
The branches must account for inertia and the local and global boundaries
must agree on lifts, in the indicated coinvariant coordinates. -/
theorem cameralDualImage (R : BasedDatum.{w,u,u}) {Θ : Type*} [Group Θ]
    (α : Θ →* R.datum.Aut) (Q : Subgroup (R.datum.weylGroup ⋊[weylAction α] Θ) ×
      Subgroup (R.datum.weylGroup ⋊[weylAction α] Θ))
    {B : Type*} (v : B → D.bad) (hv : Function.Surjective v)
    {I : B → Type t} [∀ b, Group (I b)] (π : ∀ b, I b →* R.datum.weylGroup)
    (inertia : Q.1 = ⨆ b, (inl.comp (π b)).range)
    {T : B → Type*} {H : B → Type r} {G : B → Type s}
    [∀ b, Group (T b)] [∀ b, Group (H b)] [∀ b, Group (G b)]
    (c : ∀ b, T b → D.C (v b)) (hc : ∀ b, Function.Surjective (c b))
    (δ : ∀ b, T b →* H b) (p : ∀ b, H b →* G b)
    (hp : ∀ b, Function.Surjective (p b)) (hex : ∀ b, Function.MulExact (δ b) (p b))
    (e : ∀ b, H b ≃* Multiplicative (cocharacterRep R (π b)).Coinvariants)
    (j : ∀ b, Local.CentreTorsionEquiv R (π b) k)
    (localDual : ∀ b, Local.RealizesPicardDual.{w,u,t,r,s,z} R (π b) (j b) (p b) (e b))
    (F : Type z) [Field F] [IsAlgClosed F] :
    letI := h.affine
    letI := h.smooth
    ∀ E : picardComponents X J ≃+ Coinvariants ((cameralRepresentation α).comp Q.2.subtype),
    (∀ b t n, ofAdd (Coinvariants.mk (cocharacterRep R (π b)) n) = e b (δ b t) →
      cocharacterProjection E n = D.localBoundary h (v b) (Additive.ofMul (c b t))) →
    let q := (h.componentMap X).comp (cocharacterProjection E)
    Function.Surjective q ∧
      {κ : Multiplicative R.Y →* Fˣ | ∃ ψ : Multiplicative (picardComponents X K) →* Fˣ,
        ψ.comp q.toMultiplicative = κ} =
        componentDualPoints (cameralRepresentation α) (cameralReflectionSubgroup α) Q := by
  let := h.affine
  let := h.smooth
  intro E ha q
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := (h.surjective_finite_kernel neutralReductionStatement).1 y
    obtain ⟨n, rfl⟩ := cocharacterProjection_surjective E x
    exact ⟨n, rfl⟩
  have d (b : B) : BoundaryComparison (cocharacterProjection E) (D.localBoundary h (v b))
      (c b) (δ b) (localCocharacterProjection (e b)) (p b) := by
    refine ⟨hc b, localCocharacterProjection_surjective _, hp b, hex b, ?_⟩
    intro t n he
    apply ha b t n
    exact (e b).symm_apply_eq.mp he
  ext κ
  refine (D.dualImage_iff h v hv c δ (fun b => localCocharacterProjection (e b)) p
    (cocharacterProjection E) d κ).trans ?_
  rw [cocharacterProjection_dual, componentDualPoints, Set.mem_ofPred_eq]
  apply and_congr_right
  intro _
  rw [inertia, iSup_le_iff]
  exact forall_congr' fun b => ((localDual b).2.2.2.2.1 κ).trans
    (cameralReflectionSubgroup_range_iff R α κ (π b)).symm

end NeutralKernel.Support
end Langlands.Ngo.Hitchin

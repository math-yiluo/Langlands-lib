import Langlands.Stabilization.Geometric.UnipotentCentralLifts
import Langlands.Stabilization.Geometric.UnipotentEllipticTransport
import Langlands.Stabilization.Geometric.UnipotentFactorizationProof
import Langlands.Stabilization.Geometric.UnipotentAuxiliaryParts
import Langlands.Stabilization.Geometric.CentralUnitWeightProof
import Langlands.Stabilization.Geometric.JordanLocalizationProof
import Langlands.Stabilization.Geometric.Descent.SplitEllipticity

/-! # Ordinary rational labels under change of central extension at the identity -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {G H : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {Y : GlobalCentralTorus H}
    {ζ : Z.Character} {ξ : Y.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}

/-- The orbital class of a rational unipotent with the specified character. -/
def pureClass (T : GeometricTests ζ S) (i : G.Index) {x : (G.component i).points}
    (hx : (G.component i).Unipotent x) : ζ.OrbitalClass S :=
  (RationalOrbit.pure (H := G) (i := i) ζ unipotentBounded T.arch hx).orbitalClass

theorem pureClass_elliptic (T : GeometricTests ζ S) (i : G.Index) {x : (G.component i).points}
    (hx : (G.component i).Unipotent x) :
    GlobalCentralTorus.IsGlobalElliptic G S (pureClass T i hx).val := by
  apply (RationalOrbit.pure (H := G) (i := i) ζ unipotentBounded T.arch hx).isGlobalElliptic
  change (G.component i).Elliptic 1
  apply (elliptic_iff_isElliptic _ _ hx.hasSemisimplePart_one.1).mpr
  have he := (centralUnitWeight (G.component i).reductive (Z.embed i) (Z.central i) 1).2.2.1
  rwa [map_one] at he

theorem pureClass_unipotent (D : DistributionBasis ζ S T) (i : G.Index)
    {x : (G.component i).points} (hx : (G.component i).Unipotent x) :
    ζ.IsUnipotentPart S (D.orbital (pureClass T i hx)).1 :=
  (D.mem_Γunip_iff_part _).mp
    ((RationalOrbit.pure (H := G) (i := i) ζ unipotentBounded T.arch hx).mem_Γunip_of_one D rfl)

theorem exists_pureClass (D : DistributionBasis ζ S T) (c : ζ.OrbitalClass S)
    (he : GlobalCentralTorus.IsGlobalElliptic G S c.val)
    (hu : ζ.IsUnipotentPart S (D.orbital c).1) :
    ∃ (i : G.Index) (x : (G.component i).points) (hx : (G.component i).Unipotent x),
      c = pureClass T i hx := by
  obtain ⟨i, x, hx, hm⟩ :=
    D.exists_rational_unipotent jordanLocalization he ((D.mem_Γunip_iff_part _).mpr hu)
  let a := RationalOrbit.pure (H := G) (i := i) ζ unipotentBounded T.arch hx
  exact ⟨i, x, hx, Subtype.ext ((c.eq_orbit_of_mem hm).trans
    (a.orbitalClass.eq_orbit_of_mem a.mem_orbitalClass).symm)⟩

namespace BasisTransport

/-- A one-sided condition on vanishing of orbital integrals at the original
points and their projections. It is insensitive to the scale on either orbit. -/
def PureKernels (P : BasisTransport D E) (q : GlobalCentralExtension H G) : Prop :=
  ∀ (j : H.Index) (y : (H.component j).points) (hy : (H.component j).Unipotent y) (f : T.space),
    D.invariant (D.orbital (pureClass T (q.index j) (hy.map (q.map j)))) f = 0 →
      E.invariant (E.orbital (pureClass U j hy)) (P.test f) = 0

private theorem nonzero_test (a : D.Γ) : ∃ f, D.invariant a f ≠ 0 := by
  by_contra! h
  exact (D.A a.1).ne_zero a.2 (Subtype.ext (LinearMap.ext h))

private theorem eq_of_kernel (hv : D.LocalVariation elliptic) (a b : D.Γ)
    (ha : elliptic.allowed a.1)
    (h : ∀ f, D.invariant a f = 0 → D.invariant b f = 0) : b = a := by
  obtain ⟨p, i⟩ := a
  obtain ⟨r, j⟩ := b
  have hr : p = r := by
    by_contra hpr
    obtain ⟨f, hf⟩ := nonzero_test (D := D) ⟨r,j⟩
    obtain ⟨_, _, hs⟩ := hv p ha f
    let s : Finset D.Γ := {⟨p,i⟩, ⟨r,j⟩}
    obtain ⟨g, _, _, _, hg⟩ := hs s
    have hi := hg ⟨p,i⟩ (by simp [s])
    have hj := hg ⟨r,j⟩ (by simp [s])
    rw [ite_eq_left rfl] at hi
    rw [ite_eq_right (Ne.symm hpr)] at hj
    have hz := h (f - g) (by rw [map_sub, hi, sub_self])
    rw [map_sub, hj, sub_zero] at hz
    exact hf hz
  subst r
  obtain ⟨g, hg⟩ := nonzero_test (D := D) ⟨p,i⟩
  let t := (D.invariant ⟨p,i⟩ g)⁻¹ • g
  have ht : D.invariant ⟨p,i⟩ t = 1 := by simp [t, hg]
  have he : D.A p j = D.invariant ⟨p,j⟩ t • D.A p i := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f
    have hv' := h (f - D.invariant ⟨p,i⟩ f • t) (by simp [ht])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, mul_comm] at hv'
    exact hv'
  apply congrArg (Sigma.mk p)
  by_contra hji
  have he' := congrArg (fun v => (D.A p).repr v j) he
  simp [Module.Basis.repr_self, Ne.symm hji] at he'

theorem invariant_of_kernel (P : BasisTransport D E) (hv : D.LocalVariation elliptic)
    (a : D.Γ) (b : E.Γ) (ha : elliptic.allowed a.1)
    (h : ∀ f, D.invariant a f = 0 → E.invariant b (P.test f) = 0) : b = P.invariant a := by
  obtain ⟨d, rfl⟩ := P.invariant.surjective b
  exact congrArg P.invariant (eq_of_kernel hv a d ha fun f hf =>
    (P.ordinary d.1 d.2 f).symm.trans (h f hf))

variable {P : BasisTransport D E} {q : GlobalCentralExtension H G}

theorem PureKernels.orbital (h : P.PureKernels q) (hw : ζ.WeylConstant S)
    (hv : D.LocalVariation elliptic) (j : H.Index) {y : (H.component j).points}
    (hy : (H.component j).Unipotent y) :
    E.orbital (pureClass U j hy) =
      P.invariant (D.orbital (pureClass T (q.index j) (hy.map (q.map j)))) := by
  refine P.invariant_of_kernel hv _ _ ?_ (h j y hy)
  exact (((localization D).2.2 hw).1 _).mp
    (D.admissibleΓ_of_identity _ (pureClass_unipotent D _ _))

theorem PureKernels.identity (h : P.PureKernels q) (hw : ζ.WeylConstant S)
    (hv : D.LocalVariation elliptic) {p : ζ.Part S} (hp : ζ.IsUnipotentPart S p) :
    ξ.IsUnipotentPart S (P.part p) := by
  obtain ⟨j⟩ := H.nonempty
  have hy := (H.component j).unipotentFactor_unipotent 1
  have he := pureClass_unipotent E j hy
  rw [h.orbital hw hv] at he
  rw [hp.unique (pureClass_unipotent D (q.index j) (hy.map (q.map j)))]
  exact he

/-- Global ellipticity on the identity part is transported in both directions
using only the test kernel condition in the direction of the lift. -/
theorem PureKernels.rationalClasses (h : P.PureKernels q) (hw : ζ.WeylConstant S)
    (hv : D.LocalVariation elliptic) {p : ζ.Part S} (hp : ζ.IsUnipotentPart S p) :
    P.RationalClasses p where
  forward c he hc := by
    obtain ⟨i, x, hx, rfl⟩ := exists_pureClass D c he (hc.symm ▸ hp)
    obtain ⟨j, rfl⟩ := q.bijective.2 i
    obtain ⟨y, hy⟩ := (q.toCentralExtension.unipotents j).surjective ⟨x, hx⟩
    obtain rfl : rationalPoints.map (q.map j) y.val = x := congrArg Subtype.val hy
    exact ⟨_, pureClass_elliptic U j y.property, h.orbital hw hv j y.property⟩
  backward d he hd := by
    obtain ⟨j, y, hy, rfl⟩ := exists_pureClass E d he (hd.symm ▸ h.identity hw hv hp)
    exact ⟨_, pureClass_elliptic T (q.index j) (hy.map (q.map j)), h.orbital hw hv j hy⟩

end BasisTransport

variable {M : CoefficientSystem.{0,0,0,0} F}

/-- The resulting equivalence on the stable elliptic indices of the identity
part in a resolved system. -/
def EllipticTransport.identityFibre (X : EllipticTransport M D E) (R : M.Resolved)
    {q : GlobalCentralExtension H G} (h : X.basis.PureKernels q)
    (p : ζ.Part S) (hp : ζ.IsUnipotentPart S p) :
    {j : D.delta p // (⟨p,j⟩ : D.ΔE) ∈ (X.left R.b).Δell} ≃
    {j : E.delta (X.basis.part p) //
      (⟨X.basis.part p,j⟩ : E.ΔE) ∈ (X.right R.b).Δell} := by
  refine X.stableFibre R p ?_ (h.rationalClasses X.weyl X.variation hp)
  obtain ⟨i⟩ := G.nonempty
  have hu := (G.component i).unipotentFactor_unipotent 1
  rw [hp.unique (pureClass_unipotent D i hu)]
  exact (((localization D).2.2 X.weyl).1 _).mp
    (D.admissibleΓ_of_identity _ (pureClass_unipotent D i hu))

end Langlands.Stabilization.Geometric.Descent

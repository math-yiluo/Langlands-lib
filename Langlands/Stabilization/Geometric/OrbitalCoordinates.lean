import Langlands.Stabilization.Geometric.HeightDomainProducts
import Langlands.Stabilization.Geometric.NestedConstantTerms

/-! # From local orbital quotients to the global epsilon representatives -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local

universe u v w t r s z k

namespace Langlands.Stabilization.Geometric

section Local

variable {H : Type t} [AddCommGroup H] [Module ℂ H] {U : Type r}
    [AddCommGroup U] [Module ℂ U] {Γ : Type z}

/-- The incoming values and the evaluations on the test space come from
one orbital quotient. The local tests may use different coordinates from
those of the quotient presentation. -/
structure OrbitalCoordinate (C : Submodule ℂ H) (P : Submodule ℂ U)
    (b : H →ₗ[ℂ] (Γ → ℂ)) (o : U →ₗ[ℂ] (Γ → ℂ)) where
  A : Tests.{u,v}
  cusp : Submodule ℂ A.Q
  restriction : CuspidalRestriction C A cusp
  cl : U →ₗ[ℂ] A.Q
  onto : Function.Surjective cl
  respects : ∀ y, cl y ∈ cusp → y ∈ P
  values : A.Q →ₗ[ℂ] (Γ → ℂ)
  incoming : ∀ f, b f = values (restriction.res f)
  outgoing : ∀ y, o y = values (cl y)

namespace OrbitalCoordinate

variable {C : Submodule ℂ H} {P : Submodule ℂ U} {b : H →ₗ[ℂ] (Γ → ℂ)}
    {o : U →ₗ[ℂ] (Γ → ℂ)}

theorem lift (D : OrbitalCoordinate C P b o) (f : H) :
    ∃ y, o y = b f ∧ (f ∈ C → y ∈ P) := by
  obtain ⟨y, hy⟩ := D.onto (D.restriction.res f)
  refine ⟨y, by rw [D.incoming, D.outgoing, hy], fun hf => D.respects y ?_⟩
  rw [hy]
  exact D.restriction.cusp f hf

/-- Ordinary or transferred constant terms, with the corresponding
cuspidality condition pulled back to tests. -/
def ofRestriction {A : Tests.{u,v}} {Q : Submodule ℂ A.Q}
    (R : CuspidalRestriction C A Q) (d : A.Q →ₗ[ℂ] (Γ → ℂ)) :
    OrbitalCoordinate.{u,v} C (Q.comap A.classOf) (d.comp R.res) (d.comp A.classOf) where
  A := A
  cusp := Q
  restriction := R
  cl := A.classOf
  onto := A.kernel.mkQ_surjective
  respects _ h := h
  values := d
  incoming _ := rfl
  outgoing _ := rfl

variable {M : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    {B : Type w} [AddCommGroup B] {D : HeightChart M B} {I : Type v} {Y : Type s}
    [TopologicalSpace Y] {O : OrbitalChart D I} {Z : Subgroup M} {ζ : Z →* Circle}
    {S : Set I} {p : S → Y} {hY : Y → B}
    (R : LeviRealization O Z ζ S p hY o)

/-- Evaluation on the central components at the semisimple classes of the arguments. -/
def centralValues : (centralTests O Z ζ).Q →ₗ[ℂ] (Γ → ℂ) :=
  LinearMap.pi fun γ => (R.dual γ).val.comp (centralComponent O S (hY (R.pt γ)))

/-- The weighted coordinate from a local almost compact class map, its
extension to the singular arguments and vanishing on induced arguments. -/
def ofCentral (ε : H →ₗ[ℂ] (centralTests O Z ζ).Q)
    (singular : ∀ f γ, (R.dual γ).val (centralComponent O S (hY (R.pt γ)) (ε f)) = b f γ)
    (induced : Set Γ) (hcusp : ∀ y, (∀ γ ∈ induced, o y γ = 0) → y ∈ P)
    (vanish : ∀ f ∈ C, ∀ γ ∈ induced, b f γ = 0) : OrbitalCoordinate.{u,v} C P b o where
  A := centralTests O Z ζ
  cusp := ⨅ γ ∈ induced, LinearMap.ker ((LinearMap.proj γ).comp (centralValues R))
  restriction := {
    res := ε
    cusp := by
      intro f hf
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      intro γ hγ
      exact (singular f γ).trans (vanish f hf γ hγ) }
  cl := R.cl
  onto := R.cl_surjective
  respects := by
    intro y hy
    apply hcusp y
    intro γ hγ
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hy
    exact (R.orbital_eq y γ).trans (hy γ hγ)
  values := centralValues R
  incoming f := funext fun γ => (singular f γ).symm
  outgoing y := funext (R.orbital_eq y)

end OrbitalCoordinate

end Local

namespace EpsilonData

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {s₀ : Finset V} {J : ∀ i, Submodule ℂ (H i)} {A : Type*} (E : EpsilonData s₀ J A)
    (C : ∀ i, Submodule ℂ (H i)) (D : ∀ v : s₀, HeightDomainProducts T E.Γ v.val)
    (ℓ : A → T.space →ₗ[ℂ] ℂ)

/-- A local-to-global construction for either orbital basis. The distinguished
coordinate sees only the prescribed local domain of the epsilon map. -/
def localLiftsOfCoordinates
    (compact : ∀ v, (D v).CompactFactors E.loc ℓ)
    (ordinary : ∀ (v : s₀) i, i ≠ v.val →
      OrbitalCoordinate.{w,t} (C i) ((D v).cusp i) (E.b i) ((D v).o i))
    (weighted : ∀ v : s₀,
      OrbitalCoordinate.{r,k} ((C v).comap (J v).subtype) ((D v).cusp v) (E.a v) ((D v).o v)) :
    E.LocalLifts C (fun v => (D v).tests) ℓ where
  orbital v := (D v).o
  product v := (D v).product E.loc ℓ (compact v)
  ordinary v i h := (ordinary v i h).lift
  weighted v := (weighted v).lift

end EpsilonData

end Langlands.Stabilization.Geometric

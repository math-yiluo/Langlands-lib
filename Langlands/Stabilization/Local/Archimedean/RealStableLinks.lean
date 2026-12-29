import Langlands.Stabilization.Local.Archimedean.RealFirstComparison
import Langlands.Stabilization.Local.StableLink

/-! # The two stable links and their reductions on unstable inputs (MW IX.7.1–3) -/

noncomputable section
open Classical Finset Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Local.Archimedean
open Weighted CompactSystem

universe w r k t b y z

variable {ι : Type w} {A B : ι → Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
  {L : ι → Type} [∀ G, Fintype (L G)]
  {V : ∀ G, L G → Type} [∀ G i, AddCommGroup (V G i)] [∀ G i, Module ℂ (V G i)]
  {H : Type t} [AddCommGroup H] [Module ℂ H]

/-- The entry at a Levi in the full parameter sum, including the identity. -/
def realStableEntry {J : Type} {T : Type r} {c : T → ℂ}
    {U : J → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (X : RealProperFibres.{r,b,y,0,0,t} c U H) (s : T) (i : J) : H :=
  let e := X.D.project i s
  if X.D.leviElliptic i e then X.S i e (X.η i e s) else 0

/-- Compatibility of individual entries under projection, with the full
principal datum at every group. No equality of the link sums is assumed. -/
def RealStableColumns (S : StableSystem.{0,0,w,r,k} A B W)
    (u : ∀ G i, (A G).Q →ₗ[ℂ] V G i) (Q : ∀ G i, V G i →ₗ[ℂ] H)
    (term : ∀ G, L G → (A G).Q → H) : Prop :=
  ∀ G f, ∃ X : RealProperFibres.{r,b,y,0,0,t} (S.fullWeight G) (V G) H,
    (∀ i e, X.D.leviElliptic i e → X.tr i e (u G i f) =
      ∑ s with X.D.project i s = e,
        endoscopicFactor (X.D.ambientElliptic s) (X.D.leviIndex i e) (X.D.ambientIndex s) • X.η i e s) ∧
    (∀ i v, X.lower i v = Q G i v) ∧ (∀ i, realStableEntry X none i = term G i f) ∧
    ∀ s : S.Proper G, ∃ e : L (S.child G s) ≃
        {i // X.D.leviElliptic i (X.D.project i (some s))},
      ∀ j, term (S.child G s) j (S.lift (S.child G s) (S.transfer G s f)) =
        realStableEntry X (some s) (e j).val

/-- Stable compact orbital integrals in IX.7.1(ii) and the surviving
bottom evaluation of IX.7.3(1). -/
def RealStableOrbitalLink : Prop :=
  ∀ {M : RealLevi} {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)}
    {ι : Type w} (N : ι → RealIntegralNode M D)
    {B : ι → Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{0,0,w,r,k} (fun G => (N G).tests) B W)
    (R : ∀ G, RealInvariantRows (N G)) (δ : D)
    {Z : ∀ G, (N G).L → Type z} [∀ G i, AddCommGroup (Z G i)] [∀ G i, Module ℂ (Z G i)]
    (P : ∀ G i, Module.Dual ℂ (Z G i)) (η : ∀ G i, (N G).tests.Q →ₗ[ℂ] Z G i),
    RealStableColumns.{w,r,k,0,b,y} (L := fun G => (N G).L) (V := fun G i => ((N G).X i).Iac)
      S (fun G i => (R G).theta i (N G).top) (fun G i => (R G).I i δ)
      (fun G i f => P G i (η G i f)) →
    (∀ G f, realStableIntegral N S δ G f = ∑ i, P G i (η G i f)) ∧
    ∀ G f, f ∈ LinearMap.ker (S.proj G) → ∀ m : (N G).L,
      (∀ i, i ≠ m → LinearMap.ker (S.proj G) ≤ LinearMap.ker (η G i)) →
      realStableIntegral N S δ G f = P G m (η G m f)

/-- IX.7.2(ii) before stable descent of rational theta at the top, and
IX.7.3(2) on the kernel of the stable projection. -/
def RealStableThetaLink : Prop :=
  ∀ {M : RealLevi} {D : Submodule ℂ (M.smoothTest →ₗ[ℂ] ℂ)}
    {ι : Type w} (N : ι → RealIntegralNode M D)
    {B : ι → Tests.{0,0}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{0,0,w,r,k} (fun G => (N G).tests) B W)
    (R : ∀ G, RealInvariantRows (N G)) (m : ∀ G, (N G).L), (∀ G i, m G ≤ i) →
    ∀ (ψ : ∀ G i j, ((N G).X j).tests.Test →ₗ[ℂ] ((N G).X i).Iac)
      (q : ∀ G i, ((N G).X i).Iac →ₗ[ℂ] ((N G).X (m G)).Iac),
      (∀ G, q G (m G) = LinearMap.id) →
      (∀ G j f, (R G).φ (m G) j f - ψ G (m G) j f =
        ∑ i ∈ univ.filter (m G < ·), q G i (ψ G i j f)) →
      ∀ {H : Type t} [AddCommGroup H] [Module ℂ H]
        (π : ∀ G, ((N G).X (m G)).Iac →ₗ[ℂ] H)
        {Z : ∀ G, (N G).L → Type z} [∀ G i, AddCommGroup (Z G i)] [∀ G i, Module ℂ (Z G i)]
        (P : ∀ G i, Z G i →ₗ[ℂ] H) (η : ∀ G i, (N G).tests.Q →ₗ[ℂ] Z G i),
        let u := fun G i => (N G).C.compactTheta (ψ G i) (N G).top
        let C := S.subtract (fun G => (π G).comp ((R G).theta (m G) (N G).top))
        let B' := S.subtract (fun G => (π G).comp (u G (m G)))
        let Q := S.subtract (fun G => (π G).comp ((q G (N G).top).comp ((R G).j (N G).top)))
        RealStableColumns.{w,r,k,t,b,y} (L := fun G => (N G).L) (V := fun G i => ((N G).X i).Iac)
          S u (fun G i => (π G).comp (q G i))
          (fun G i f => if i = (N G).top then Q G f else P G i (η G i f)) →
        (∀ G f, C G f = Q G f + ∑ i ∈ univ.erase (N G).top, P G i (η G i f)) ∧
        ∀ G f, f ∈ LinearMap.ker (S.proj G) → m G ≠ (N G).top →
          P G (m G) (η G (m G) f) = B' G f →
          (∀ i, i ≠ m G → i ≠ (N G).top → LinearMap.ker (S.proj G) ≤ LinearMap.ker (η G i)) →
          C G f = B' G f + Q G f

def RealStableLinksStatement : Prop :=
  RealIntegralLinkStatement → RealStableOrbitalLink.{w,r,k,b,y,z} ∧ RealStableThetaLink.{w,r,k,t,b,y,z}

end Langlands.Stabilization.Local.Archimedean

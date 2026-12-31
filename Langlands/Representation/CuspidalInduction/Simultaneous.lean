import Langlands.Representation.CuspidalInduction.KPApplication

/-! Name the assignment uniformly across carrier universes. This
supplements the existential formulation of Theorem 1.1 and A.4 by
exhibiting the same orbits for all test representations. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
open Langlands.Covering.KaplanSzpruch Langlands.BruhatTits.SpecialCompact Cover
open RootMotion RootMotion.Actual
attribute [local instance] affineSource pointTopology
universe k u v w z
variable {κ : Type k} [Field κ] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {q : E →* rationalPoints G} (ext : Extension q)

def Simultaneous (χ : q.ker →* κˣ) : Prop :=
  letI : TotallyDisconnectedSpace E :=
    (rational_cover D.isConnectedReductive ext).2.2.2.1.totallyDisconnectedSpace
  letI := MulAction.compHom D.ReducedBuilding q
  ∀ A : SmoothRep.{k,v,w} κ E, GenuineCuspidal (ProperPair G) χ A →
    let O := commonOrbit h ext A
    IsAdmissible A.representation ∧ DepthLaw (strict h) q A.representation ∧
    OrbitTypes.{k,v,u,w,z} A.representation O ∧
    (∀ (Cyc : Subgroup κˣ) (e : q.ker ≃* Cyc), χ = character e →
      ∀ j : At (strict h) q (coverDepth (strict h) q A.representation),
        Present (K := strict h) j A.representation → GenuineOrbit e (strict h) A.representation j O) ∧
    ∀ B : SmoothRep.{k,v,z} κ E, GenuineCuspidal (ProperPair G) χ B →
      ∀ f : A.representation.Equiv B.representation, transport f O = commonOrbit h ext B

variable (models : PointModels D (weak h) (strict h))
    (joint : JointSpecialCompactBasisExistenceStatement.{u})
include models joint

theorem simultaneous (ks : LocalSplittingsStatement.{u,v})
    (hp : ((ringChar 𝓀[F] : ℕ) : κ) ≠ 0) (χ : q.ker →* κˣ) :
    Simultaneous.{k,u,v,w,z} h ext χ := by
  let _ : TotallyDisconnectedSpace E :=
    (rational_cover D.isConnectedReductive ext).2.2.2.1.totallyDisconnectedSpace
  let _ := MulAction.compHom D.ReducedBuilding q
  intro A a
  have pro := pro_of_models h models
  have src := field_orbit h pro joint ks hp ext a
  refine ⟨src.2.1,src.1,src.types a.1 a.2.1,?_,fun B b =>
    src.natural (field_orbit h pro joint ks hp ext b)⟩
  rintro Cyc e rfl j occ
  exact src.genuine e a.1 a.2.1 j rfl occ

variable [IsTopologicalGroup (rationalPoints G)] [T2Space (rationalPoints G)]

def NamedOrbits (κ : Type k) [Field κ] : Prop :=
  letI : TotallyDisconnectedSpace (rationalPoints G) :=
    (rational_cover D.isConnectedReductive identity_extension).2.2.2.1.totallyDisconnectedSpace
  (∀ A : SmoothRep.{k,u,w} κ (rationalPoints G), Cuspidal G A →
    let O := commonOrbit h identity_extension A
    IsAdmissible A.representation ∧ Realizes A.representation (strict h) O ∧
    OrbitTypes.{k,u,u,w,z} A.representation O ∧ PositiveType (weak h) (strict h) A O ∧
    ∀ B : SmoothRep.{k,u,z} κ (rationalPoints G), Cuspidal G B →
      ∀ f : A.representation.Equiv B.representation, transport f O = commonOrbit h identity_extension B) ∧
  ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (q : E →* rationalPoints G) (ext : Extension q) (Cyc : Subgroup κˣ) (e : q.ker ≃* Cyc),
    Simultaneous.{k,u,v,w,z} h ext (character e)

theorem named_orbits (ks0 : LocalSplittingsStatement.{u,u}) (ks : LocalSplittingsStatement.{u,v})
    (hp : ((ringChar 𝓀[F] : ℕ) : κ) ≠ 0) : NamedOrbits.{k,u,v,w,z} h κ := by
  let _ : TotallyDisconnectedSpace (rationalPoints G) :=
    (rational_cover D.isConnectedReductive identity_extension).2.2.2.1.totallyDisconnectedSpace
  refine ⟨?_,fun _ _ _ _ _ _ ext _ e => simultaneous h ext models joint ks hp (character e)⟩
  intro A a
  have pro := pro_of_models h models
  have src := field_orbit h pro joint ks0 hp identity_extension ((cuspidal_iff A).mp a).identity
  obtain ⟨adm,real,types,pos⟩ := Constructed.ordinary_spec.{k,u,w,z} src a.1 iwasawaDecomposition
    genericMinimalParabolic minimalParabolicConjugacy
  exact ⟨adm,real,types,pos,fun B b =>
    src.natural (field_orbit h pro joint ks0 hp identity_extension ((cuspidal_iff B).mp b).identity)⟩

end CuspidalInduction

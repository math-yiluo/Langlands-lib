import Langlands.Representation.CuspidalInduction.Simultaneous
import Langlands.Representation.CuspidalInduction.IntersectionHom

/-! Full stabilizers in §12. The two transporter cosets and the actual
Hom on the intersection are computed for the chosen orbit, including
for wild extensions. Nothing about compact constituents is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction
open Langlands MulAction Inertia
universe k u v w z

section
variable {κ : Type k} [Field κ] {E : Type v} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {X : Type u} [MulAction E X]
    {V : Type w} [AddCommGroup V] [Module κ V]
    {π : Representation κ E V} {O : Set (X × Submodule κ V)}

/-- The restriction formula in the type assertion works for every
endomorphism. This avoids equating the universes for both carriers. -/
private theorem self_transport (types : OrbitTypes.{k,v,u,w,z} π O)
    (f : π.Equiv π) : transport f O = O := by
  obtain ⟨P,s,_,_,all⟩ := types
  have stable (x : X) (U : Submodule κ V) (hit : (x,U) ∈ O) :
      U.map f.toLinearEquiv.toLinearMap = U := by
    obtain ⟨same,_,_,_,_,_,_,_,e,_,restrict⟩ := all x U hit
    rw [← same]
    have into (a : π.Equiv π) (w : (s.fiber x).toSubmodule) :
        a.toLinearEquiv w.val ∈ (s.fiber x).toSubmodule := by
      rw [show a.toLinearEquiv w.val = (e.symm a.toIntertwiningMap w).val from
        (restrict a.toIntertwiningMap w).symm]
      exact (e.symm a.toIntertwiningMap w).property
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact into f ⟨w,hw⟩
    intro hv
    exact ⟨f.symm.toLinearEquiv v,into f.symm ⟨v,hv⟩,f.toLinearEquiv.apply_symm_apply v⟩
  ext p
  constructor
  · rintro ⟨⟨x,U⟩,hit,rfl⟩
    change (x,U.map f.toLinearEquiv.toLinearMap) ∈ O
    rwa [stable x U hit]
  exact fun hp => ⟨p,hp,Prod.ext rfl (stable p.1 p.2 hp)⟩

private theorem transporter_cosets (x y : X) (g : E) (hg : g • x = y) :
    {a : E | a • x = y} = (fun b => g * b) '' (stabilizer E x : Set E) ∧
    {a : E | a • x = y} = (fun b => b * g) '' (stabilizer E y : Set E) := by
  constructor <;> ext a <;> constructor
  · intro ha
    change a • x = y at ha
    exact ⟨g⁻¹*a,mem_stabilizer_iff.mpr (by rw [mul_smul,ha,← hg,inv_smul_smul]),
      mul_inv_cancel_left g a⟩
  · rintro ⟨b,hb,rfl⟩
    change b ∈ stabilizer E x at hb
    change (g*b) • x = y
    rw [mul_smul,mem_stabilizer_iff.mp hb,hg]
  · intro ha
    change a • x = y at ha
    exact ⟨a*g⁻¹,mem_stabilizer_iff.mpr (by rw [mul_smul,← hg,inv_smul_smul,ha,hg]),
      inv_mul_cancel_right a g⟩
  · rintro ⟨b,hb,rfl⟩
    change b ∈ stabilizer E y at hb
    change (b*g) • x = y
    rw [mul_smul,hg,mem_stabilizer_iff.mp hb]
end

open Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology RootMotion RootMotion.Actual Cover
attribute [local instance] affineSource pointTopology
variable {κ : Type k} [Field κ] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} {h : ChartData D}
    {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {q : E →* rationalPoints G}

def PointTransport (D : ParahoricBuildingData G) (q : E →* rationalPoints G)
    (A : SmoothRep κ E) (O : Set (D.ReducedBuilding × Submodule κ A)) : Prop :=
  ∀ (x y : D.ReducedBuilding)
    (U : Subrepresentation (A.representation.comp (above q x).subtype))
    (W : Subrepresentation (A.representation.comp (above q y).subtype)),
    (x,U.toSubmodule) ∈ O → (y,W.toSubmodule) ∈ O →
    IsOpen (above q x : Set E) ∧ Subgroup.center E ≤ above q x ∧
    CompactSpace ((above q x) ⧸ (Subgroup.center E).subgroupOf (above q x)) ∧
    (∀ g : E, Nontrivial (Representation.IntertwiningMap
      (U.toRepresentation.comp (sourceHom g (above q x) (above q y)))
      (W.toRepresentation.comp (targetHom g (above q x) (above q y)))) ↔ q g • x = y) ∧
    {a : E | U.toSubmodule.map (A.representation a) = W.toSubmodule} = {a | q a • x = y} ∧
    ∀ g : E, q g • x = y →
      {a | q a • x = y} = (fun b => g * b) '' (above q x : Set E) ∧
      {a | q a • x = y} = (fun b => b * g) '' (above q y : Set E)

private theorem point_transport (h : ChartData D) (ext : Extension q) (A : SmoothRep κ E)
    (irr : A.IsIrreducible) {O : Set (D.ReducedBuilding × Submodule κ A)}
    (types : letI := MulAction.compHom D.ReducedBuilding q
             OrbitTypes.{k,v,u,w,z} A.representation O) :
    PointTransport D q A O := by
  let _ := h.metric
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ := MulAction.compHom D.ReducedBuilding q
  intro x y U W hx hy
  have op (t : D.ReducedBuilding) : IsOpen (stabilizer E t : Set E) :=
    (h.level.openStab t).preimage ext.cont
  have triv (t : D.ReducedBuilding) : Subgroup.center E ≤ stabilizer E t :=
    fun _ he => center_fixes D t (project_center ext.onto he)
  have cp : CompactModulo (Subgroup.center E) (stabilizer E x : Set E) :=
    lift_mod_center ext (center_fg D.isConnectedReductive)
      (bounded_point h (center_index D.isConnectedReductive) x)
  have nat := self_transport types
  obtain ⟨P,s,eq,_,all⟩ := types
  obtain ⟨ex,_,_,_,moves,_⟩ := all x _ hx
  have ey := (all y _ hy).1
  have nz : P x ≠ 0 := by rw [← eq] at hx; exact hx.1
  refine ⟨op x,triv x,cp.quotient (triv x) ((stabilizer E x).isClosed_of_isOpen (op x)),
    ?_,Set.ext fun a => moves a y _ hy,fun g hg => transporter_cosets x y g hg⟩
  intro g
  rw [← intersection_hom]
  have sx : s.fiber x = U := by ext; rw [ex]
  have sy : s.fiber y = W := by ext; rw [ey]
  subst U W
  rw [← eq] at nat
  exact s.full_intertwining irr nz A.isSmooth op nat triv cp y g

variable [IsTopologicalGroup (rationalPoints G)] [T2Space (rationalPoints G)]

/-- Apply the full transporter test to both parts of the simultaneous
assignment in the main theorem. The test objects have arbitrary universes. -/
theorem NamedOrbits.section12 (names : NamedOrbits.{k,u,v,w,z} h κ) :
    letI : TotallyDisconnectedSpace (rationalPoints G) :=
      (rational_cover D.isConnectedReductive identity_extension).2.2.2.1.totallyDisconnectedSpace
    (∀ A : SmoothRep.{k,u,w} κ (rationalPoints G), Cuspidal G A →
      PointTransport D (MonoidHom.id _) A (commonOrbit h identity_extension A)) ∧
    ∀ (B : Type v) [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
      (f : B →* rationalPoints G) (c : Extension f) (Cyc : Subgroup κˣ) (e : f.ker ≃* Cyc)
      (C : Canonical f) (A : SmoothRep.{k,v,w} κ B), C.GenuineInput e A →
      letI : TotallyDisconnectedSpace B :=
        (rational_cover D.isConnectedReductive c).2.2.2.1.totallyDisconnectedSpace
      PointTransport D f A (commonOrbit h c A) := by
  let _ : TotallyDisconnectedSpace (rationalPoints G) :=
    (rational_cover D.isConnectedReductive identity_extension).2.2.2.1.totallyDisconnectedSpace
  constructor
  · intro A a
    exact point_transport h identity_extension A a.1 (names.1 A a).2.2.1
  intro B _ _ _ _ f c Cyc e C A a
  let _ : TotallyDisconnectedSpace B :=
    (rational_cover D.isConnectedReductive c).2.2.2.1.totallyDisconnectedSpace
  exact point_transport h c A a.1
    (names.2 B f c Cyc e A ((C.genuine_input_iff e A).mp a)).2.2.1

end CuspidalInduction

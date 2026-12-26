import Langlands.Endoscopy.CoTempered.PacketDiagramProof

/-! # The marked normalized vertical and the unique scalar on its image -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries
open Langlands.Endoscopy.Classification Parameter GenericIntertwining PairedExtension
open Langlands.Endoscopy.LocalFactor Filter _root_.Topology
open scoped Classical

universe u g r i o t v k a l z j w m n
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 100000

/-- Nonvanishing already on the chosen standard summand, after the top action. -/
theorem selected_nonzero {X : StarData.{u,g,r,i,o}} {M : StarMaps X}
    (spec : M.Specialization) : ∃ f, M.vertical (M.top (M.into f)) ≠ 0 := by
  have hi : X.π.IsIrreducible :=
    (X.ambient.packet.label X.ambient.occ).val.exists_eq.choose_spec.choose
  have := (Representation.irreducible_iff_isSimpleModule_asModule _).mp hi
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℂ X.G) X.π.representation.asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : X.π.representation.asModule)
  have hmem : X.incl v ∈ Set.range X.incl := Set.mem_range_self v
  rw [← spec.1] at hmem
  obtain ⟨f,hf⟩ := hmem
  change M.vertical (M.into f) = X.incl v at hf
  refine ⟨f, ?_⟩
  rw [spec.2, map_smul, hf]
  apply smul_ne_zero
  · split
    · exact one_ne_zero
    · exact (AddChar.val_isUnit _ _).ne_zero
  · exact fun h => hv (X.injective (h.trans (map_zero X.incl).symm))

theorem scalar_unique {X : StarData.{u,g,r,i,o}} {M : StarMaps X} (spec : M.Specialization)
    {c d : ℂ} (hc : ∀ f, M.paired (M.vertical f) = c • M.vertical (M.top f))
    (hd : ∀ f, M.paired (M.vertical (M.into f)) = d • M.vertical (M.top (M.into f))) : d = c := by
  obtain ⟨f,hf⟩ := selected_nonzero spec
  exact (smul_left_injective ℂ hf) ((hd f).symm.trans (hc (M.into f)))

variable {V : Type t} [Group V] [TopologicalSpace V]
  {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
  {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
  {X : StarData.{u,g,max g r,i,o}}
  {G : Index (Quadratic V)} {ψ : G.Param} {p : (L.table G.extension).Presentation (G.key ψ)}
  [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
  {T : StarKeyData X (L.table G.extension) p} {N : p.Counts} {y : N.Occ}
  {M : StarMarked (L.ops G.extension) S T N y} {paired : X.I.act.IntertwiningMap X.I.act}

namespace MarkedInput
variable (A : MarkedInput.{u,g,r,i,o,t,v,k,a,l,z,j,w,m,n} M paired)

local notation "J₀" => A.Z.images
local notation "x₀" => exponents X.factors.b A.Z.e 0

/-- The vertical is the quotient of the normalized long operator after
reordering. Both the image continuation and the selected test use `c`. -/
structure Output where
  binary : Binary (T := T) paired A.Z.M
  c : ℂ
  unit : c ≠ 0
  extension : ExtendsAtZero X.factors.ratio c
  maximal : Function.Bijective (A.Z.F 0)
  vertical : ∀ f, (A.Z.refined binary).image ((A.Z.refined binary).maps.vertical f) =
    (J₀).left.quotient 0 (A.Z.upper.reorder (x₀) ((A.Z.refined binary).source f))
  long : ∀ f, (J₀).left.inclusion 0 ((A.Z.refined binary).image ((A.Z.refined binary).maps.vertical f)) =
    A.Z.upper.long (x₀) (A.Z.upper.reorder (x₀) ((A.Z.refined binary).source f))
  selected : (A.Z.refined binary).maps.Specialization
  detects : let U := (A.Z.refined binary).maps
            ∃ f, U.vertical (U.top (U.into f)) ≠ 0
  image : (J₀).diagram.compact.charts.OnImage (J₀).bottom c
  square : let U := (A.Z.refined binary).maps
           ∀ f, paired (U.vertical f) = c • U.vertical (U.top f)
  inverse : let Z := (J₀).diagram.compact.fiber 0
            ∀ f, Z.right.vertical (Z.sorted f) = c⁻¹ • Z.maximal (Z.left.vertical f)
  criterion : (A.Z.refined binary).maps.Acts ↔ X.Equation

/-- Choose the diagram before evaluating the scalar arithmetically. -/
def output (packet : L.PacketInput G)
    (op : HEq paired ((L.ops G.extension).blockOp p T.one T.j p.flipAll
      (((L.table G.extension).packet p.residual).toSupport y.1)).selfMap)
    (norm : PacketCoordinates.Normalized (L.ops G.extension) p)
    (free : ((L.table G.extension).packet p.residual).MultiplicityFree) : A.Output :=
  Classical.choice (by
    obtain ⟨bij,b,spec,criterion,_,_,_,c,hc,unit,img,full,inv,_⟩ :=
      packetDiagram L M paired A packet op norm free
    let E := A.Z.refined b
    refine ⟨⟨b,c,unit,hc,bij,E.vertical,?_,spec,selected_nonzero spec,img,full,inv,criterion⟩⟩
    intro f
    rw [E.vertical]
    exact DFunLike.congr_fun ((J₀).left.factor 0) (A.Z.upper.reorder (x₀) (E.source f)))

namespace Output
variable {A} (O : A.Output)
set_option quotPrecheck false
local notation "E₀" => A.Z.refined O.binary
local notation "U₀" => (E₀).maps

theorem unique {d : ℂ}
    (hd : ∀ f, paired ((U₀).vertical ((U₀).into f)) = d • (U₀).vertical ((U₀).top ((U₀).into f))) :
    d = O.c := scalar_unique O.selected O.square hd

theorem value (eqn : X.Equation) :
    O.c = if Even X.b then X.ambientValue else X.ambientValue / X.residualValue :=
  O.extension.unique eqn

/-- The corollary can use precisely these maps without rechoosing a scalar. -/
theorem test (eqn : X.Equation) : StarTest (U₀) :=
  ⟨O.selected, eqn, O.c, O.extension, O.square⟩

end Output
end MarkedInput
end Langlands.Endoscopy.CoTempered.MainDiagram.PacketSeries

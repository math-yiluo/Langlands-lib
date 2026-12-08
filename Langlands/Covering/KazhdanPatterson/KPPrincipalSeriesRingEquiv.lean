import Langlands.Covering.KazhdanPatterson.CoverRingEquivTransport
import Langlands.Representation.Induction.SmoothModuleTransport

/-! # Genuine principal series of covers of `GL_r` over isomorphic fields

Let `e : F ≃+* F'` be a ring isomorphism of nonarchimedean local fields and
`Φ : σ.Extension ≃* σ'.Extension` an isomorphism of covers of `GL_r` lying over `GL_r(e)`, a
homeomorphism for open-splitting topologies `D` and `D'`. This module pulls inducing data of
genuine principal series back along `Φ` and identifies the principal series, their scalar values
and their standard intertwining integrals.
-/

noncomputable section

open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons)
open NormalizedTwoCocycle.Extension (inl projection)
open GroupTheory (IsMaximalCommutative isMaximalCommutative_iff_centralizer_eq)
open ClosedSemidirect (Triple)

attribute [local instance] trivialCoefficientAction

universe u v

/-- Maximal commutativity pulls back along a group isomorphism. -/
theorem isMaximalCommutative_comap_mulEquiv {G G' : Type*} [Group G] [Group G']
    {U : Subgroup G'} (hU : IsMaximalCommutative U) (e : G ≃* G') :
    IsMaximalCommutative (U.comap e.toMonoidHom) := by
  have h := (isMaximalCommutative_iff_centralizer_eq U).mp hU
  apply (isMaximalCommutative_iff_centralizer_eq _).mpr
  ext x
  change x ∈ Subgroup.centralizer (U.comap e.toMonoidHom : Set G) ↔ e x ∈ U
  constructor
  · intro hx
    rw [← h]
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    have hy' : e.symm y ∈ (U.comap e.toMonoidHom : Set G) := by simpa using hy
    have hxy := Subgroup.mem_centralizer_iff.mp hx (e.symm y) hy'
    simpa only [map_mul, e.apply_symm_apply] using congrArg e hxy
  · intro hx
    rw [← h] at hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    apply e.injective
    exact (by simpa only [map_mul] using Subgroup.mem_centralizer_iff.mp hx (e y) hy)

section Transport

variable {F : Type u} {F' : Type v} [Field F] [Field F'] [ValuativeRel F] [ValuativeRel F']
  [TopologicalSpace F] [TopologicalSpace F'] [IsNonarchimedeanLocalField F]
  [IsNonarchimedeanLocalField F'] (e : F ≃+* F') {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {σ' : CentralTwoCocycle (GeneralLinear r F') (rootsOfUnity n F')}
  (Φ : σ.Extension ≃* σ'.Extension)
  (hΦ : ∀ x, projection σ' (Φ x) = generalLinearRingEquiv e (projection σ x))
  {D : LocalSplitData (projection σ)} {D' : LocalSplitData (projection σ')}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ε' : FaithfulCoefficientCharacter (rootsOfUnity n F')}

/-- `Φ` as an isomorphism of topological groups, for the topologies of `D` and `D'`. -/
def coverContinuousEquiv (hcont : @Continuous _ _ D.topology D'.topology Φ)
    (hcont' : @Continuous _ _ D'.topology D.topology Φ.symm) :
    letI := D.topology
    letI := D'.topology
    σ.Extension ≃ₜ* σ'.Extension :=
  letI := D.topology
  letI := D'.topology
  { Φ with
    continuous_toFun := hcont
    continuous_invFun := hcont' }

@[simp]
theorem coverContinuousEquiv_apply (hcont : @Continuous _ _ D.topology D'.topology Φ)
    (hcont' : @Continuous _ _ D'.topology D.topology Φ.symm) (x : σ.Extension) :
    coverContinuousEquiv Φ hcont hcont' x = Φ x := rfl

namespace KPPrincipalSeriesCharacter

/-- Inducing data `P` at `F` and `P'` at `F'` correspond under `Φ`: the restriction of `Φ` to
the preimages of the diagonal torus matches the inducing subgroups and the characters. -/
structure Corresponds (P : KPPrincipalSeriesCharacter σ D ε)
    (P' : KPPrincipalSeriesCharacter σ' D' ε') : Prop where
  mem_iff : ∀ x, x ∈ P.subgroup ↔ leviPreimageEquiv e Φ hΦ x ∈ P'.subgroup
  character_eq : ∀ x : P.subgroup,
    P'.character ⟨leviPreimageEquiv e Φ hΦ x, (mem_iff x).mp x.property⟩ = P.character x

/-- The restriction of `Φ` from the pulled-back inducing subgroup to the inducing subgroup. -/
def comapRestrict (P' : KPPrincipalSeriesCharacter σ' D' ε') :
    P'.subgroup.comap (leviPreimageEquiv e Φ hΦ).toMonoidHom →* P'.subgroup :=
  ((leviPreimageEquiv e Φ hΦ).toMonoidHom.comp (Subgroup.subtype _)).codRestrict P'.subgroup
    (fun x => x.property)

variable (μ : rootsOfUnity n F ≃* rootsOfUnity n F') (hΦinl : ∀ a, Φ (inl σ a) = inl σ' (μ a))
  (hcont : @Continuous _ _ D.topology D'.topology Φ) (hε : ∀ a, ε'.val (μ a) = ε.val a)

/-- The pullback of inducing data along `Φ`: the inducing subgroup is the preimage and the
character is the composite with `Φ`. -/
def comap (P' : KPPrincipalSeriesCharacter σ' D' ε') : KPPrincipalSeriesCharacter σ D ε where
  subgroup := P'.subgroup.comap (leviPreimageEquiv e Φ hΦ).toMonoidHom
  maximal := isMaximalCommutative_comap_mulEquiv P'.maximal _
  character := P'.character.comp (comapRestrict e Φ hΦ P')
  continuous_character := by
    let : TopologicalSpace σ.Extension := D.topology
    let : TopologicalSpace σ'.Extension := D'.topology
    have h : Continuous (fun x : P'.subgroup.comap (leviPreimageEquiv e Φ hΦ).toMonoidHom =>
        Φ ((x : leviPreimage (singletons r) σ) : σ.Extension)) :=
      hcont.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact P'.continuous_character.comp ((h.subtype_mk _).subtype_mk _)
  coefficient a := by
    rw [← hε a, ← P'.coefficient (μ a)]
    apply congrArg P'.character
    exact Subtype.ext (Subtype.ext (hΦinl a))

theorem corresponds_comap (P' : KPPrincipalSeriesCharacter σ' D' ε') :
    (comap e Φ hΦ μ hΦinl hcont hε P').Corresponds e Φ hΦ P' where
  mem_iff _ := Iff.rfl
  character_eq _ := rfl

omit [ValuativeRel F] [ValuativeRel F'] [TopologicalSpace F] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField F'] in
include hΦ in
/-- `Φ` intertwines the conjugations by corresponding lifts of a permutation matrix. -/
theorem leviPreimageEquiv_torusPermutationConj {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation r F w) {g' : σ'.Extension}
    (hg' : projection σ' g' = GeneralLinear.permutation r F' w) (hgg' : Φ g = g')
    (x : leviPreimage (singletons r) σ) :
    leviPreimageEquiv e Φ hΦ (torusPermutationConj σ hg x) =
      torusPermutationConj σ' hg' (leviPreimageEquiv e Φ hΦ x) := by
  apply Subtype.ext
  change Φ (g⁻¹ * (x : σ.Extension) * g) = g'⁻¹ * Φ (x : σ.Extension) * g'
  rw [← hgg', map_mul, map_mul, map_inv]

/-- Correspondence is preserved by the Weyl twists by corresponding lifts. -/
theorem Corresponds.weylTwist {P : KPPrincipalSeriesCharacter σ D ε}
    {P' : KPPrincipalSeriesCharacter σ' D' ε'} (h : P.Corresponds e Φ hΦ P')
    {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation r F w) {g' : σ'.Extension}
    (hg' : projection σ' g' = GeneralLinear.permutation r F' w) (hgg' : Φ g = g') :
    (P.weylTwist hg).Corresponds e Φ hΦ (P'.weylTwist hg') where
  mem_iff x := by
    change torusPermutationConj σ hg x ∈ P.subgroup ↔
      torusPermutationConj σ' hg' (leviPreimageEquiv e Φ hΦ x) ∈ P'.subgroup
    rw [← leviPreimageEquiv_torusPermutationConj e Φ hΦ hg hg' hgg']
    exact h.mem_iff _
  character_eq x := by
    change P'.character ⟨torusPermutationConj σ' hg' (leviPreimageEquiv e Φ hΦ x), _⟩ =
      P.character ⟨torusPermutationConj σ hg x, x.property⟩
    rw [← h.character_eq ⟨torusPermutationConj σ hg x, x.property⟩]
    congr 1
    exact Subtype.ext (leviPreimageEquiv_torusPermutationConj e Φ hΦ hg hg' hgg' x).symm

variable {P : KPPrincipalSeriesCharacter σ D ε} {P' : KPPrincipalSeriesCharacter σ' D' ε'}

/-- The restriction of `Φ` to the corresponding inducing subgroups. -/
def Corresponds.subgroupEquiv (h : P.Corresponds e Φ hΦ P') : P.subgroup ≃* P'.subgroup where
  toFun x := ⟨leviPreimageEquiv e Φ hΦ x, (h.mem_iff x).mp x.property⟩
  invFun y := ⟨(leviPreimageEquiv e Φ hΦ).symm y, (h.mem_iff _).mpr (by
    rw [MulEquiv.apply_symm_apply]
    exact y.property)⟩
  left_inv x := Subtype.ext ((leviPreimageEquiv e Φ hΦ).symm_apply_apply x)
  right_inv y := Subtype.ext ((leviPreimageEquiv e Φ hΦ).apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul (leviPreimageEquiv e Φ hΦ) x.val y.val)

@[simp]
theorem Corresponds.subgroupEquiv_apply_coe (h : P.Corresponds e Φ hΦ P') (x : P.subgroup) :
    ((h.subgroupEquiv e Φ hΦ x : leviPreimage (singletons r) σ') : σ'.Extension) =
      Φ ((x : leviPreimage (singletons r) σ) : σ.Extension) := rfl

variable (hn : (n : F) ≠ 0) (hn' : (n : F') ≠ 0)
  (hcont' : @Continuous _ _ D'.topology D.topology Φ.symm)

/-- The restriction of `Φ` to the Levi factors of the lifted Borel subgroups, as an isomorphism
of topological groups. -/
def leviContinuousEquiv :
    letI := D.topology
    letI := D'.topology
    @Triple.M _ _ D.topology (kpParabolicTriple σ D hn (singletons r)) ≃ₜ*
      @Triple.M _ _ D'.topology (kpParabolicTriple σ' D' hn' (singletons r)) :=
  letI := D.topology
  letI := D'.topology
  ClosedSemidirect.transportSubgroupEquiv (coverContinuousEquiv Φ hcont hcont')
    (fun x => (map_mem_kpParabolicTriple_M_iff e Φ hΦ D D' hn hn' x).symm)

/-- The torus representations of corresponding inducing data are isomorphic. -/
def Corresponds.torusTransport (h : P.Corresponds e Φ hΦ P') :
    letI := D.topology
    letI := D'.topology
    Representation.Equiv
      (P'.torusRepresentation.obj.representation.comp
        (leviContinuousEquiv e Φ hΦ hcont hn hn' hcont').toMonoidHom)
      P.torusRepresentation.obj.representation :=
  letI := D.topology
  letI := D'.topology
  letI := D.isTopologicalGroup
  letI := D'.isTopologicalGroup
  Induction.transportSmoothInducedEquiv (leviContinuousEquiv e Φ hΦ hcont hn hn' hcont')
    (h.subgroupEquiv e Φ hΦ) (LinearEquiv.refl ℂ ℂ) (fun _ => Subtype.ext rfl) (fun q w => by
      change ((P'.character (h.subgroupEquiv e Φ hΦ q) : ℂ) • w) = (P.character q : ℂ) • w
      rw [← h.character_eq q]
      rfl)

include hcont hcont' in
/-- The genuine principal series of corresponding inducing data are isomorphic: the map sends
`f'` to `x ↦ f' (Φ x)`, with values identified by `Corresponds.torusTransport`. -/
def Corresponds.principalSeriesTransport (h : P.Corresponds e Φ hΦ P') :
    letI := D.topology
    letI := D'.topology
    Representation.Equiv
      ((P'.principalSeries hn').obj.representation.comp Φ.toMonoidHom)
      (P.principalSeries hn).obj.representation := by
  letI := D.topology
  letI := D'.topology
  letI := D.isTopologicalGroup
  letI := D'.isTopologicalGroup
  letI : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : LocallyCompactSpace (GeneralLinear r F') :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F' r
  letI := D.locallyCompactSpace
  letI := D'.locallyCompactSpace
  let T := kpParabolicTriple σ D hn (singletons r)
  let T' := kpParabolicTriple σ' D' hn' (singletons r)
  let L := (h.torusTransport e Φ hΦ hcont hn hn' hcont').symm
  exact Triple.trivialNormalizedInductionTransport T T' (coverContinuousEquiv Φ hcont hcont')
    (fun x => (map_mem_kpParabolicTriple_M_iff e Φ hΦ D D' hn hn' x).symm)
    (fun x => (map_mem_kpParabolicTriple_U_iff e Φ hΦ D D' hn hn' x).symm)
    (fun x => (map_mem_kpParabolicTriple_P_iff e Φ hΦ D D' hn hn' x).symm)
    P.torusRepresentation.obj P'.torusRepresentation.obj L.toLinearEquiv
    (fun m v => Representation.IntertwiningMap.isIntertwining _ _ L.toIntertwiningMap m v)

/-- Scalar values under the principal series isomorphism. -/
theorem Corresponds.scalarValue_principalSeriesTransport (h : P.Corresponds e Φ hΦ P')
    (f : letI := D'.topology; (P'.principalSeries hn').obj) (x : σ.Extension) :
    P.scalarValue hn (h.principalSeriesTransport e Φ hΦ hcont hn hn' hcont' f) x =
      P'.scalarValue hn' f (Φ x) := by
  change (f.val.val (Φ x)).val.val (leviContinuousEquiv e Φ hΦ hcont hn hn' hcont' 1) =
    (f.val.val (Φ x)).val.val 1
  exact congrArg (f.val.val (Φ x)).val.val (map_one (leviContinuousEquiv e Φ hΦ hcont hn hn' hcont'))

/-- The intertwiner at `F` corresponding to an intertwiner `I'` at `F'`: the composite of the
inverse principal series isomorphism at the source, `I'`, and the principal series isomorphism
at the target. -/
def Corresponds.intertwinerTransport (h : P.Corresponds e Φ hΦ P')
    {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation r F w) {g' : σ'.Extension}
    (hg' : projection σ' g' = GeneralLinear.permutation r F' w) (hgg' : Φ g = g')
    (I' : KPPrincipalSeriesIntertwiner hn' P' (P'.weylTwist hg')) :
    KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg) :=
  letI := D.topology
  letI := D'.topology
  let TP := h.principalSeriesTransport e Φ hΦ hcont hn hn' hcont'
  let TQ := (h.weylTwist e Φ hΦ hg hg' hgg').principalSeriesTransport e Φ hΦ hcont hn hn' hcont'
  { toLinearMap := TQ.toLinearMap ∘ₗ I'.toLinearMap ∘ₗ TP.symm.toLinearMap
    isIntertwining' := fun x => by
      apply LinearMap.ext
      intro f
      have h1 := Representation.IntertwiningMap.isIntertwining _ _ TP.symm.toIntertwiningMap x f
      have h2 := Representation.IntertwiningMap.isIntertwining _ _ I' (Φ x)
        (TP.symm.toIntertwiningMap f)
      have h3 := Representation.IntertwiningMap.isIntertwining _ _ TQ.toIntertwiningMap x
        (I' (TP.symm.toIntertwiningMap f))
      exact (congrArg (fun v => TQ.toIntertwiningMap (I' v)) h1).trans
        ((congrArg TQ.toIntertwiningMap h2).trans h3) }

/-- Scalar values of the transported intertwiner. -/
theorem Corresponds.scalarValue_intertwinerTransport (h : P.Corresponds e Φ hΦ P')
    {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation r F w) {g' : σ'.Extension}
    (hg' : projection σ' g' = GeneralLinear.permutation r F' w) (hgg' : Φ g = g')
    (I' : KPPrincipalSeriesIntertwiner hn' P' (P'.weylTwist hg'))
    (f : letI := D.topology; (P.principalSeries hn).obj) (x : σ.Extension) :
    (P.weylTwist hg).scalarValue hn
        (h.intertwinerTransport e Φ hΦ hcont hn hn' hcont' hg hg' hgg' I' f) x =
      (P'.weylTwist hg').scalarValue hn'
        (I' ((h.principalSeriesTransport e Φ hΦ hcont hn hn' hcont').symm f)) (Φ x) :=
  (h.weylTwist e Φ hΦ hg hg' hgg').scalarValue_principalSeriesTransport e Φ hΦ hcont hn hn'
    hcont' _ x

/-- The restriction of `Φ` to the lifted radical intersections, as an isomorphism of topological
groups. -/
def intertwiningSubgroupEquiv {g : σ.Extension} {g' : σ'.Extension} (hgg' : Φ g = g') :
    letI := D.topology
    letI := D'.topology
    kpIntertwiningSubgroup σ D hn g ≃ₜ* kpIntertwiningSubgroup σ' D' hn' g' :=
  letI := D.topology
  letI := D'.topology
  ClosedSemidirect.transportSubgroupEquiv (coverContinuousEquiv Φ hcont hcont') (fun x => by
    subst hgg'
    exact (map_mem_kpIntertwiningSubgroup_iff e Φ hΦ D D' hn hn' g x).symm)

/-- The pullback of a measure on the lifted radical intersection at `F'`. -/
def intertwiningMeasureComap {g : σ.Extension} {g' : σ'.Extension} (hgg' : Φ g = g')
    (μ' : @Measure (kpIntertwiningSubgroup σ' D' hn' g') (kpIntertwiningBorel σ' D' hn' g')) :
    @Measure (kpIntertwiningSubgroup σ D hn g) (kpIntertwiningBorel σ D hn g) :=
  letI := D.topology
  letI := D'.topology
  letI := kpIntertwiningBorel σ D hn g
  letI := kpIntertwiningBorel σ' D' hn' g'
  Measure.map (intertwiningSubgroupEquiv e Φ hΦ hcont hn hn' hcont' hgg').symm μ'

/-- The pullback of a Haar measure is a Haar measure. -/
theorem isHaarMeasure_intertwiningMeasureComap {g : σ.Extension} {g' : σ'.Extension}
    (hgg' : Φ g = g')
    (μ' : @Measure (kpIntertwiningSubgroup σ' D' hn' g') (kpIntertwiningBorel σ' D' hn' g'))
    (hμ' : letI := D'.topology; letI := kpIntertwiningBorel σ' D' hn' g'; μ'.IsHaarMeasure) :
    letI := D.topology
    letI := kpIntertwiningBorel σ D hn g
    (intertwiningMeasureComap e Φ hΦ hcont hn hn' hcont' hgg' μ').IsHaarMeasure := by
  let : TopologicalSpace σ.Extension := D.topology
  let : TopologicalSpace σ'.Extension := D'.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : IsTopologicalGroup σ'.Extension := D'.isTopologicalGroup
  let : MeasurableSpace (kpIntertwiningSubgroup σ D hn g) := kpIntertwiningBorel σ D hn g
  let : MeasurableSpace (kpIntertwiningSubgroup σ' D' hn' g') := kpIntertwiningBorel σ' D' hn' g'
  have : BorelSpace (kpIntertwiningSubgroup σ D hn g) := ⟨rfl⟩
  have : BorelSpace (kpIntertwiningSubgroup σ' D' hn' g') := ⟨rfl⟩
  exact ContinuousMulEquiv.isHaarMeasure_map μ'
    (intertwiningSubgroupEquiv e Φ hΦ hcont hn hn' hcont' hgg').symm

/-- The standard integral formula transports: if `I'` is given by the standard integral for
`μ'`, the transported intertwiner is given by the standard integral for the pulled-back
measure. -/
theorem Corresponds.hasKPIntertwiningIntegral_intertwinerTransport
    (h : P.Corresponds e Φ hΦ P') {w : Equiv.Perm (Fin r)} {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation r F w) {g' : σ'.Extension}
    (hg' : projection σ' g' = GeneralLinear.permutation r F' w) (hgg' : Φ g = g')
    (μ' : @Measure (kpIntertwiningSubgroup σ' D' hn' g') (kpIntertwiningBorel σ' D' hn' g'))
    (I' : KPPrincipalSeriesIntertwiner hn' P' (P'.weylTwist hg'))
    (hI' : HasKPIntertwiningIntegral hn' P' hg' μ' I') :
    HasKPIntertwiningIntegral hn P hg (intertwiningMeasureComap e Φ hΦ hcont hn hn' hcont' hgg' μ')
      (h.intertwinerTransport e Φ hΦ hcont hn hn' hcont' hg hg' hgg' I') := by
  let : TopologicalSpace σ.Extension := D.topology
  let : TopologicalSpace σ'.Extension := D'.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : IsTopologicalGroup σ'.Extension := D'.isTopologicalGroup
  let : MeasurableSpace (kpIntertwiningSubgroup σ D hn g) := kpIntertwiningBorel σ D hn g
  let : MeasurableSpace (kpIntertwiningSubgroup σ' D' hn' g') := kpIntertwiningBorel σ' D' hn' g'
  have : BorelSpace (kpIntertwiningSubgroup σ D hn g) := ⟨rfl⟩
  have : BorelSpace (kpIntertwiningSubgroup σ' D' hn' g') := ⟨rfl⟩
  let TP := h.principalSeriesTransport e Φ hΦ hcont hn hn' hcont'
  let ΦU := intertwiningSubgroupEquiv e Φ hΦ hcont hn hn' hcont' hgg'
  let E := ΦU.symm.toHomeomorph.toMeasurableEquiv
  intro f x
  obtain ⟨hint, heq⟩ := hI' (TP.symm f) (Φ x)
  have hf (y : σ.Extension) : P.scalarValue hn f y = P'.scalarValue hn' (TP.symm f) (Φ y) := by
    rw [← h.scalarValue_principalSeriesTransport e Φ hΦ hcont hn hn' hcont']
    congr 1
    exact (TP.apply_symm_apply f).symm
  have hcomp : (fun a : kpIntertwiningSubgroup σ D hn g => P.scalarValue hn f (g⁻¹ * a.val * x)) ∘ E =
      fun a' : kpIntertwiningSubgroup σ' D' hn' g' =>
        P'.scalarValue hn' (TP.symm f) (g'⁻¹ * a'.val * Φ x) := by
    funext a'
    change P.scalarValue hn f (g⁻¹ * Φ.symm a'.val * x) = _
    rw [hf, map_mul, map_mul, map_inv, Φ.apply_symm_apply, hgg']
  refine ⟨?_, ?_⟩
  · have hE := (integrable_map_equiv (μ := μ') E
      (fun a : kpIntertwiningSubgroup σ D hn g => P.scalarValue hn f (g⁻¹ * a.val * x))).mpr
      (by rw [hcomp]; exact hint)
    exact hE
  · rw [h.scalarValue_intertwinerTransport e Φ hΦ hcont hn hn' hcont' hg hg' hgg' I' f x, heq]
    have hE := integral_map_equiv (μ := μ') E
      (fun a : kpIntertwiningSubgroup σ D hn g => P.scalarValue hn f (g⁻¹ * a.val * x))
    have hE2 : ∫ a', P.scalarValue hn f (g⁻¹ * (E a').val * x) ∂μ' =
        ∫ a', P'.scalarValue hn' (TP.symm f) (g'⁻¹ * a'.val * Φ x) ∂μ' := by
      congr 1
    exact (hE.trans hE2).symm

end KPPrincipalSeriesCharacter

end Transport

end Langlands.KazhdanPatterson

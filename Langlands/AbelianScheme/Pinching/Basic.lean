import WeilConjectures.AlgebraicGeometry.Modules.FreeGeneratorIso
import WeilConjectures.AlgebraicGeometry.Modules.DescentGlue

/-! # Pinchings of schemes along sections and the modules glued from trivial bundles -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

/-- A pinching datum on a scheme `Y`: schemes `C i` with morphisms `π i : C i ⟶ Y`, and, for
every node `e`, two morphisms `σ false e`, `σ true e` from a scheme `T` to the components
`C (β false e)`, `C (β true e)` having the same composite to `Y`. -/
structure Pinching (Y : Scheme.{u}) {I E : Type} (β : Bool → E → I) where
  /-- The components. -/
  C : I → Scheme.{u}
  /-- The morphisms from the components. -/
  π : ∀ i, C i ⟶ Y
  /-- The scheme parametrizing each node. -/
  T : Scheme.{u}
  /-- The two branches of each node. -/
  σ : ∀ b e, T ⟶ C (β b e)
  glue : ∀ e, σ false e ≫ π (β false e) = σ true e ≫ π (β true e)

namespace Pinching

variable {Y : Scheme.{u}} {I E : Type} {β : Bool → E → I} (D : Pinching Y β)

/-- The node `e`, as a morphism to `Y`. -/
def τ (e : E) : D.T ⟶ Y := D.σ false e ≫ D.π _

theorem σ_π (b : Bool) (e : E) : D.σ b e ≫ D.π _ = D.τ e := by
  cases b
  · rfl
  · exact (D.glue e).symm

/-- The part of the node `e` lying over an open `U` of `Y`. -/
abbrev N (e : E) (U : Y.Opens) : D.T.Opens := D.τ e ⁻¹ᵁ U

theorem N_mono (e : E) {U V : Y.Opens} (h : V ≤ U) : D.N e V ≤ D.N e U :=
  (D.τ e).preimage_mono h

theorem N_le (b : Bool) (e : E) (U : Y.Opens) :
    D.N e U ≤ D.σ b e ⁻¹ᵁ (D.π (β b e) ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, D.σ_π]

/-- The value of a function on the preimage of `U` in a component along a branch of the node
`e`. -/
def ev (b : Bool) (e : E) (U : Y.Opens) :
    Γ(D.C (β b e), D.π (β b e) ⁻¹ᵁ U) ⟶ Γ(D.T, D.N e U) :=
  (D.σ b e).appLE _ _ (D.N_le b e U)

theorem ev_app (b : Bool) (e : E) (U : Y.Opens) (f : Γ(Y, U)) :
    D.ev b e U ((D.π _).app U f) = (D.τ e).app U f := by
  have := Scheme.Modules.presheaf_map_app_app_eq_of_comp_eq (D.σ_π b e) (D.N_le b e U)
    le_rfl f
  exact this.trans (Scheme.presheaf_map_id_apply _ _)

theorem ev_map (b : Bool) (e : E) {U V : Y.Opens} (h : V ≤ U)
    (x : Γ(D.C (β b e), D.π (β b e) ⁻¹ᵁ U)) :
    D.ev b e V ((D.C _).presheaf.map (homOfLE ((D.π _).preimage_mono h)).op x) =
      D.T.presheaf.map (homOfLE (D.N_mono e h)).op (D.ev b e U x) := by
  simp only [ev, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- Over `U`, sections of `𝒪_Y` are exactly the families of sections on the preimages of `U`
in the components taking equal values at the two branches of each node. -/
structure IsPinchingOn (U : Y.Opens) : Prop where
  app_injective : Function.Injective fun (f : Γ(Y, U)) (i : I) ↦ (D.π i).app U f
  exists_app_eq : ∀ (g : ∀ i, Γ(D.C i, D.π i ⁻¹ᵁ U)),
    (∀ e, D.ev false e U (g _) = D.ev true e U (g _)) → ∃ f : Γ(Y, U), ∀ i, (D.π i).app U f = g i

/-- The pinching property on every open of `Y`. -/
def IsPinching : Prop := ∀ U, D.IsPinchingOn U

variable (u : E → Γ(D.T, ⊤))

/-- The twisting function `u e` restricted to the part of the node over `U`. -/
def tw (e : E) (U : Y.Opens) : Γ(D.T, D.N e U) := D.T.presheaf.map (homOfLE le_top).op (u e)

theorem tw_top (e : E) : D.tw u e ⊤ = u e := by
  change D.T.presheaf.map (homOfLE (le_rfl : (⊤ : D.T.Opens) ≤ ⊤)).op (u e) = u e
  exact Scheme.presheaf_map_id_apply _ _

theorem tw_map (e : E) {U V : Y.Opens} (h : V ≤ U) :
    D.T.presheaf.map (homOfLE (D.N_mono e h)).op (D.tw u e U) = D.tw u e V := by
  simp only [tw, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- The families of sections of the components over the preimages of `U` whose values at the
two branches of each node `e` differ by the factor `u e`. -/
def kSections (U : Y.Opens) : AddSubgroup (∀ i, Γ(D.C i, D.π i ⁻¹ᵁ U)) where
  carrier := {s | ∀ e, D.ev true e U (s _) = D.tw u e U * D.ev false e U (s _)}
  add_mem' {s t} hs ht e := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add] at *
    rw [hs e, ht e, mul_add]
  zero_mem' e := by simp
  neg_mem' {s} hs e := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, map_neg] at *
    rw [hs e, mul_neg]

variable {D u} in
@[ext]
lemma kSections.ext {U : Y.Opens} {s t : D.kSections u U} (h : ∀ i, s.1 i = t.1 i) : s = t :=
  Subtype.ext (funext h)

instance (U : Y.Opens) : SMul Γ(Y, U) (D.kSections u U) where
  smul r s := ⟨fun i ↦ (D.π i).app U r * s.1 i, fun e ↦ by
    change D.ev true e U ((D.π _).app U r * s.1 _) =
      D.tw u e U * D.ev false e U ((D.π _).app U r * s.1 _)
    rw [map_mul, map_mul, ev_app, ev_app, s.2 e]
    exact mul_left_comm _ _ _⟩

variable {D u} in
@[simp]
lemma kSections.smul_apply {U : Y.Opens} (r : Γ(Y, U)) (s : D.kSections u U) (i : I) :
    (r • s).1 i = (D.π i).app U r * s.1 i :=
  rfl

instance (U : Y.Opens) : Module Γ(Y, U) (D.kSections u U) where
  one_smul s := by ext; simp
  mul_smul r r' s := by ext; simp [mul_assoc]
  smul_zero r := by ext; simp
  smul_add r s s' := by ext; simp [mul_add]
  add_smul r r' s := by ext; simp [add_mul]
  zero_smul s := by ext; simp

/-- Restriction of families of sections. -/
def kRes {U V : Y.Opens} (h : V ≤ U) : D.kSections u U →+ D.kSections u V where
  toFun s := ⟨fun i ↦ (D.C i).presheaf.map (homOfLE ((D.π i).preimage_mono h)).op (s.1 i),
    fun e ↦ by
      change D.ev true e V ((D.C _).presheaf.map _ (s.1 _)) =
        D.tw u e V * D.ev false e V ((D.C _).presheaf.map _ (s.1 _))
      rw [D.ev_map true e h, D.ev_map false e h, s.2 e, map_mul, D.tw_map u e h]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- The presheaf of abelian groups underlying `K u`. -/
def kPresheaf : Y.Opensᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (D.kSections u U.unop)
  map {U V} i := AddCommGrpCat.ofHom (D.kRes u i.unop.le)
  map_id U := by
    ext s i
    exact Scheme.presheaf_map_id_apply (X := D.C i) _ _
  map_comp i j := by
    ext s a
    exact (Scheme.presheaf_map_map_apply (X := D.C a) _ _ _).symm

instance (U : Y.Opensᵒᵖ) : Module (Y.ringCatSheaf.obj.obj U) ((D.kPresheaf u).obj U) :=
  inferInstanceAs (Module Γ(Y, U.unop) (D.kSections u U.unop))

lemma kPresheaf_map_smul {U V : Y.Opensᵒᵖ} (i : U ⟶ V) (r : Y.ringCatSheaf.obj.obj U)
    (s : (D.kPresheaf u).obj U) :
    (D.kPresheaf u).map i (r • s) = Y.ringCatSheaf.obj.map i r • (D.kPresheaf u).map i s := by
  refine kSections.ext fun a ↦ ?_
  have e := congr($((D.π a).naturality i) r)
  change (D.C a).presheaf.map _ ((D.π a).app _ r * _) = (D.π a).app _ (Y.presheaf.map i r) * _
  rw [map_mul]
  exact congrArg (· * _) e.symm

lemma isSheaf_kPresheaf : TopCat.Presheaf.IsSheaf (D.kPresheaf u) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U s hs
  have hc (i : I) : TopCat.Presheaf.IsCompatible (D.C i).presheaf
      (fun a ↦ D.π i ⁻¹ᵁ U a) (fun a ↦ (s a).1 i) := by
    intro a b
    exact congrArg (fun t : D.kSections u (U a ⊓ U b) ↦ t.1 i) (hs a b)
  choose t ht htu using fun i ↦ TopCat.Sheaf.existsUnique_gluing' (D.C i).sheaf
    (fun a ↦ D.π i ⁻¹ᵁ U a) (D.π i ⁻¹ᵁ iSup U)
    (fun a ↦ homOfLE ((D.π i).preimage_mono (le_iSup U a)))
    ((D.π i).preimage_iSup U).le _ (hc i)
  change (∀ i, Γ(D.C i, D.π i ⁻¹ᵁ iSup U)) at t
  have hmem : t ∈ D.kSections u (iSup U) := by
    intro e
    refine D.T.sheaf.eq_of_locally_eq' (fun a ↦ D.N e (U a)) (D.N e (iSup U))
      (fun a ↦ homOfLE (D.N_mono e (le_iSup U a))) ((D.τ e).preimage_iSup U).le _ _ ?_
    intro a
    change D.T.presheaf.map _ _ = D.T.presheaf.map _ _
    have ht' (i : I) := ht i a
    change ∀ i, (D.C i).presheaf.map _ (t i) = (s a).1 i at ht'
    rw [← D.ev_map true e (le_iSup U a), map_mul, D.tw_map u e (le_iSup U a),
      ← D.ev_map false e (le_iSup U a), ht', ht']
    exact (s a).2 e
  refine ⟨⟨t, hmem⟩, fun a ↦ kSections.ext fun i ↦ ht i a,
    fun z hz ↦ kSections.ext fun i ↦ htu i _ ?_⟩
  exact fun a ↦ congrArg (fun t : D.kSections u (U a) ↦ t.1 i) (hz a)

/-- The sheaf of modules obtained by requiring the branch values of a family of functions to
differ by the given twisting functions. -/
def K : Y.Modules where
  val := PresheafOfModules.ofPresheaf (D.kPresheaf u) fun _ _ ↦ D.kPresheaf_map_smul u
  isSheaf := D.isSheaf_kPresheaf u

variable {D u} in
/-- The component of a section of `K`. -/
def kVal {U : Y.Opens} (s : Γ(D.K u, U)) (i : I) : Γ(D.C i, D.π i ⁻¹ᵁ U) := s.1 i

variable {D u} in
lemma kVal_compat {U : Y.Opens} (s : Γ(D.K u, U)) (e : E) :
    D.ev true e U (kVal s _) = D.tw u e U * D.ev false e U (kVal s _) := s.2 e

variable {D u} in
lemma kVal_ext {U : Y.Opens} {s t : Γ(D.K u, U)}
    (h : ∀ i, kVal s i = kVal t i) : s = t := kSections.ext h

variable {D u} in
@[simp] lemma kVal_smul {U : Y.Opens} (r : Γ(Y, U)) (s : Γ(D.K u, U)) (i : I) :
    kVal (r • s) i = (D.π i).app U r * kVal s i := rfl

variable {D u} in
@[simp] lemma kVal_map {U V : Y.Opens} (h : V ≤ U) (s : Γ(D.K u, U)) (i : I) :
    kVal ((D.K u).presheaf.map (homOfLE h).op s) i =
      (D.C i).presheaf.map (homOfLE ((D.π i).preimage_mono h)).op (kVal s i) := rfl

/-- A section with invertible components generates the twisted module freely. -/
theorem isFreeGenerator_of_isUnit (hD : D.IsPinching) {U : Y.Opens} (s : Γ(D.K u, U))
    (hs : ∀ i, IsUnit (kVal s i)) : IsFreeGenerator s := by
  intro V h
  let t := (D.K u).presheaf.map (homOfLE h).op s
  have ht (i : I) : IsUnit (kVal t i) := by
    rw [kVal_map h]
    exact (hs i).map _
  refine ⟨fun a b hab ↦ (hD V).app_injective (funext fun i ↦ ?_), fun z ↦ ?_⟩
  · exact (ht i).mul_left_inj.mp (congrArg (fun v ↦ kVal v i) hab)
  · choose v hv using fun i ↦ ht i
    let g (i : I) := kVal z i * ((v i)⁻¹ : Γ(D.C i, D.π i ⁻¹ᵁ V)ˣ)
    have hg (i : I) : g i * kVal t i = kVal z i := by
      dsimp only [g]
      rw [← hv i, mul_assoc]
      simp
    have hcompat (e : E) : D.ev false e V (g _) = D.ev true e V (g _) := by
      apply ((ht (β true e)).map (D.ev true e V).hom).mul_left_inj.mp
      have htrue := congrArg (D.ev true e V) (hg (β true e))
      have hfalse := congrArg (D.ev false e V) (hg (β false e))
      simp only [map_mul] at htrue hfalse
      rw [htrue, kVal_compat z, kVal_compat t, mul_left_comm, hfalse]
    obtain ⟨r, hr⟩ := (hD V).exists_app_eq g hcompat
    refine ⟨r, kVal_ext fun i ↦ ?_⟩
    rw [kVal_smul, hr, hg]

/-- Every point has a neighbourhood on which the twisted module has a section invertible
component by component. -/
def HasLocalUnits : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ ∃ s : Γ(D.K u, U), ∀ i, IsUnit (kVal s i)

theorem isInvertible_K (hD : D.IsPinching) (h : D.HasLocalUnits u) :
    SheafOfModules.IsInvertible.{u, u, u} (D.K u) := by
  choose U hU s hs using h
  refine SheafOfModules.isInvertible_of_forall_over_unit (M := D.K u) U ?_
    (fun y ↦ ⟨(D.isFreeGenerator_of_isUnit u hD (s y) (hs y)).overIso⟩)
  rw [Opens.coversTop_iff]
  exact top_unique fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hU y⟩

end Pinching

end Langlands.AbelianScheme
